import Foundations.Substitutions.WilsonTick.FieldContinuumReferenceAction

/-! A centre twist across a spatial seam is an exact symmetry of
the native Wilson histories. Local reads off that seam can be
compared after synchronizing this finite winding label. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Filter YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations Doeblin
open scoped ENNReal BigOperators Quaternion

noncomputable section

variable {a : Axis} {n : Side} {N : ℕ}

/-- The sign on a positive link that crosses the specified spatial
seam. No divisibility or parity condition is imposed on the side. -/
def wilsonSeamSign (d : Flat a) (e : Tile a n) : SUtwo.El :=
  if e.2 = d ∧ (e.1 d).val+1 = n.val then centralNegative else 1

def wilsonSeamTwist (d : Flat a) (X : Leaf SUtwo a n) : Leaf SUtwo a n :=
  fun e => wilsonSeamSign d e * X e

private theorem seam_sign_comm (d : Flat a) (e : Tile a n) (Y : SUtwo.El) :
    wilsonSeamSign d e*Y = Y*wilsonSeamSign d e := by
  unfold wilsonSeamSign
  split
  · exact centralNegative_comm Y
  · simp

private theorem seam_sign_square (d : Flat a) (e : Tile a n) :
    wilsonSeamSign d e*wilsonSeamSign d e = 1 := by
  unfold wilsonSeamSign
  split
  · calc
      centralNegative*centralNegative = centralNegative⁻¹*centralNegative := by rw [centralNegative_inv]
      _ = 1 := inv_mul_cancel _
  · simp

private theorem seam_twist_involutive (d : Flat a) : Function.Involutive (wilsonSeamTwist (n := n) d) := by
  intro X
  funext e
  unfold wilsonSeamTwist
  rw [← mul_assoc,seam_sign_square,one_mul]

private theorem seam_twist_continuous (d : Flat a) :
    Continuous (wilsonSeamTwist (n := n) d) := by
  exact continuous_pi fun e => continuous_const.mul (continuous_apply e)

private def seamTwistEquiv (d : Flat a) : Leaf SUtwo a n ≃ᵐ Leaf SUtwo a n where
  toEquiv := (seam_twist_involutive d).toPerm (wilsonSeamTwist d)
  measurable_toFun := (seam_twist_continuous d).measurable
  measurable_invFun := (seam_twist_continuous d).measurable

private theorem seam_twist_haar (d : Flat a) :
    MeasurePreserving (wilsonSeamTwist d) (trans n SUtwo a) (trans n SUtwo a) :=
  measurePreserving_pi _ _ fun e => measurePreserving_mul_left SUtwo.probHaar (wilsonSeamSign d e)

private theorem seam_sign_parallel (d q : Flat a) (ne : d ≠ q) (x : Row a n) :
    wilsonSeamSign d (forward a x q,d) = wilsonSeamSign d (x,d) := by
  have h : forward a x q d = x d := by
    simp [forward,ne]
  simp [wilsonSeamSign,h]

/-- Both opposite occurrences of a parallel plaquette link see the
same seam sign. Thus a twist preserves the complete plaquette. -/
theorem seam_twist_small_loop (d : Flat a) (X : Leaf SUtwo a n) (f : SmallFace a n) :
    smallLoop a (wilsonSeamTwist d X) f = smallLoop a X f := by
  let b := f.2.val.1
  let c := f.2.val.2
  let x := f.1
  have bc : b ≠ c := fun h => (ne_of_lt f.2.property) (congrArg Subtype.val h)
  have off (r : Row a n) (q : Flat a) (h : q ≠ d) :
      wilsonSeamTwist d X (r,q) = X (r,q) := by simp [wilsonSeamTwist,wilsonSeamSign,h]
  change wilsonSeamTwist d X (x,b)*wilsonSeamTwist d X (forward a x b,c)*
      (wilsonSeamTwist d X (forward a x c,b))⁻¹*(wilsonSeamTwist d X (x,c))⁻¹ =
    X (x,b)*X (forward a x b,c)*(X (forward a x c,b))⁻¹*(X (x,c))⁻¹
  by_cases hb : b = d
  · have hc : c ≠ d := hb ▸ bc.symm
    rw [off _ c hc,off _ c hc]
    unfold wilsonSeamTwist
    rw [show wilsonSeamSign d (forward a x c,b) = wilsonSeamSign d (x,b) from
      by rw [hb]; exact seam_sign_parallel d c hc.symm x]
    let s := wilsonSeamSign d (x,b)
    let W := X (x,b)*X (forward a x b,c)*(X (forward a x c,b))⁻¹
    calc
      _ = (s*W*s⁻¹)*(X (x,c))⁻¹ := by dsimp [s,W]; group
      _ = _ := by
        rw [show s*W*s⁻¹ = W by rw [show s*W = W*s from seam_sign_comm d (x,b) W]; group]
  · by_cases hc : c = d
    · rw [off _ b hb,off _ b hb]
      unfold wilsonSeamTwist
      rw [show wilsonSeamSign d (forward a x b,c) = wilsonSeamSign d (x,c) from
        by rw [hc]; exact seam_sign_parallel d b (Ne.symm hb) x]
      let s := wilsonSeamSign d (x,c)
      let W := X (forward a x b,c)*(X (forward a x c,b))⁻¹*(X (x,c))⁻¹
      calc
        _ = X (x,b)*(s*W*s⁻¹) := by dsimp [s,W]; group
        _ = _ := by
          rw [show s*W*s⁻¹ = W by rw [show s*W = W*s from seam_sign_comm d (x,c) W]; group]
          dsimp [W]
          group
    · rw [off _ b hb,off _ c hc,off _ b hb,off _ c hc]

/-- The same sign is present at both times of a temporal face. -/
theorem seam_twist_connect (d : Flat a) (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n)
    (e : Tile a n) :
    connect a (wilsonSeamTwist d X) (wilsonSeamTwist d Y) u e = connect a X Y u e := by
  let s := wilsonSeamSign d e
  let g := X e * u (forward a e.1 e.2) * (Y e)⁻¹
  change (s*X e)*u (forward a e.1 e.2)*(s*Y e)⁻¹*(u e.1)⁻¹ = g*(u e.1)⁻¹
  have cancel : s*g*s⁻¹ = g := by rw [show s*g = g*s from seam_sign_comm d e g]; group
  calc
    _ = (s*g*s⁻¹)*(u e.1)⁻¹ := by dsimp [g]; group
    _ = _ := by rw [cancel]

private theorem seam_twist_even_part (d : Flat a) (β : ℝ) (X : Leaf SUtwo a n) :
    evenPart a β (wilsonSeamTwist d X) = evenPart a β X := by
  unfold evenPart potential
  simp only [seam_twist_small_loop]

private theorem seam_twist_transition (d : Flat a) (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    transition a (wilsonSeamTwist d X) (wilsonSeamTwist d Y) u = transition a X Y u := by
  unfold transition
  simp only [seam_twist_connect]

private theorem seam_twist_weight (d : Flat a) (β : ℝ) (X Y : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    Slice.weight a β (wilsonSeamTwist d X) (wilsonSeamTwist d Y) u = Slice.weight a β X Y u := by
  unfold Slice.weight
  rw [seam_twist_even_part,seam_twist_even_part,seam_twist_transition]

private theorem seam_twist_heat (d : Flat a) (β : ℝ) (X Y : Leaf SUtwo a n) :
    heatR a β (wilsonSeamTwist d X) (wilsonSeamTwist d Y) = heatR a β X Y := by
  unfold heatR
  simp only [seam_twist_weight]

private theorem seam_twist_top {β : ℝ} (hβ : 0 ≤ β) (d : Flat a) (X : Leaf SUtwo a n) :
    top (trans n SUtwo a) (heatR a β) (wilsonSeamTwist d X) = top (trans n SUtwo a) (heatR a β) X :=
  (slab_bounds (G := SUtwo) (a := a) (n := n) hβ).top_invariant (seamTwistEquiv d)
    (seam_twist_haar d) (seam_twist_heat d β) X

private theorem seam_twist_temporal_weight {β : ℝ} (hβ : 0 ≤ β)
    (d : Flat a) (X Y : Leaf SUtwo a n) :
    temporalWeight β (wilsonSeamTwist d X) (wilsonSeamTwist d Y) = temporalWeight β X Y := by
  unfold temporalWeight kin
  rw [seam_twist_transition,seam_twist_even_part,seam_twist_top hβ]

private theorem seam_twist_temporal_row {β : ℝ} (hβ : 0 ≤ β)
    (d : Flat a) (X Y : Leaf SUtwo a n) :
    temporalRow β (wilsonSeamTwist d X) (wilsonSeamTwist d Y) = temporalRow β X Y := by
  have norm : temporalNormalizer β (wilsonSeamTwist d X) = temporalNormalizer β X := by
    unfold temporalNormalizer
    have mp : MeasurePreserving (seamTwistEquiv (n := n) d) (trans n SUtwo a) (trans n SUtwo a) :=
      seam_twist_haar d
    calc
      _ = ∫ Y,temporalWeight β (wilsonSeamTwist d X) (wilsonSeamTwist d Y) ∂trans n SUtwo a :=
        (mp.integral_comp' (fun Y : Leaf SUtwo a n => temporalWeight β (wilsonSeamTwist d X) Y)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall (seam_twist_temporal_weight hβ d X))
  exact congrArg₂ (· / ·) (seam_twist_temporal_weight hβ d X Y) norm

private theorem seam_twist_vacuum_preserving {β : ℝ} (hβ : 0 ≤ β) (d : Flat a) :
    let ν := trans n SUtwo a
    let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
    MeasurePreserving (wilsonSeamTwist d) ρ ρ := by
  intro ν ρ
  let T := wilsonSeamTwist (n := n) d
  let h := top ν (heatR (G := SUtwo) (n := n) a β)
  let p := fun X => ENNReal.ofReal (h X ^ 2 / ∫ z, h z ^ 2 ∂ν)
  have P : MeasurePreserving T ν ν := seam_twist_haar (n := n) d
  have pm : Measurable p := ((heat_top_continuous hβ).measurable.pow_const 2 |>.div_const _).ennreal_ofReal
  have inv (X) : p (T X) = p X := by
    unfold p h T
    rw [seam_twist_top hβ]
  refine ⟨P.measurable, ?_⟩
  change (Measure.map T (ν.withDensity p)) = ν.withDensity p
  simpa only [inv] using (map_density_composition P p pm)

/-- Twist one replica at every recorded slice and at the vacuum
parent. This is a symmetry of the original path measure. -/
def wilsonTwistSecondHistory (d : Flat a) (z : PairedHistory N a n) : PairedHistory N a n :=
  ((z.1.1,wilsonSeamTwist d z.1.2),fun j => ((z.2 j).1,wilsonSeamTwist d (z.2 j).2))

set_option maxHeartbeats 800000 in
theorem wilson_twist_second_history_preserving {β : ℝ} (hβ : 0 ≤ β) (d : Flat a) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    MeasurePreserving (wilsonTwistSecondHistory d) μ μ := by
  intro μ
  let ν := trans n SUtwo a
  let ρ := wilsonVacuumLaw ν (top ν (heatR a β))
  let _ : IsProbabilityMeasure ρ :=
    (heat_ground (a := a) (n := n) (G := SUtwo) hβ).wilson_vacuum_probability
  let base := (ρ.prod ρ).prod (Measure.pi fun _ : Fin N => ν.prod ν)
  let T := wilsonTwistSecondHistory (n := n) (N := N) d
  let p (z : PairedHistory N a n) :=
    ENNReal.ofReal (wilsonHistoryDensity (wilsonDirectPairRow β) z.1 z.2)
  have move : MeasurePreserving T base base :=
    ((MeasurePreserving.id ρ).prod (seam_twist_vacuum_preserving hβ d)).prod
      (measurePreserving_pi _ _ fun _ => (MeasurePreserving.id ν).prod (seam_twist_haar d))
  have pm : Measurable p :=
    (history_density_joint_bm _ (direct_pair_row_bm hβ) N).1.ennreal_ofReal
  have same (z : PairedHistory N a n) : p (T z) = p z := by
    apply congrArg ENNReal.ofReal
    unfold wilsonHistoryDensity
    apply Finset.prod_congr rfl
    intro i _
    have node (s : Fin (N+1)) :=
      show (Fin.cons (α := fun _ => WilsonSlicePair a n) (T z).1 (T z).2 s) =
        ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 s).1,
          wilsonSeamTwist d (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 s).2) from
        by induction s using Fin.cases <;> rfl
    rw [node,node]
    unfold wilsonDirectPairRow
    rw [seam_twist_temporal_row hβ]
  refine ⟨move.measurable,?_⟩
  change (base.withDensity p).map T = base.withDensity p
  simpa only [same] using (map_density_composition move p pm)

private def windingLineTile (d : Flat a) (i : ℕ) : Tile a n :=
  ((Pi.single d (i:Per n) : Row a n),d)

/-- The ordered product of the actual spatial links on one
positive winding line through row zero. -/
def wilsonSpatialWindingReturn (d : Flat a) (X : Leaf SUtwo a n) : SUtwo.El :=
  ((List.range n.val).map fun i => X (windingLineTile d i)).prod

theorem seam_twist_winding_return (d : Flat a) (X : Leaf SUtwo a n) :
    wilsonSpatialWindingReturn d (wilsonSeamTwist d X) =
      centralNegative*wilsonSpatialWindingReturn d X := by
  have side : 0 < n.val := n.pos
  let k := n.val-1
  have kl : k+1 = n.val := by dsimp [k]; omega
  have word : List.range n.val = List.range k++[k] := by rw [← kl,List.range_succ]
  have value (i : ℕ) (hi : i < n.val) : (((windingLineTile d i : Tile a n).1 d).val) = i := by
    have eq : (windingLineTile d i : Tile a n).1 d = (i:Per n) := by
      simp [windingLineTile]
    rw [eq,ZMod.val_natCast_of_lt hi]
  have first : ((List.range k).map fun i => wilsonSeamTwist d X (windingLineTile d i)) =
      (List.range k).map (fun i => X (windingLineTile d i)) := by
    apply List.map_congr_left
    intro i hi
    have bound := List.mem_range.mp hi
    have nq : ¬ ((windingLineTile d i : Tile a n).1 d).val+1 = n.val := by
      rw [value i (by omega)]
      omega
    simp [wilsonSeamTwist,wilsonSeamSign,nq]
  have last : wilsonSeamTwist d X (windingLineTile d k) = centralNegative*X (windingLineTile d k) := by
    unfold wilsonSeamTwist wilsonSeamSign
    rw [if_pos ⟨rfl, (congrArg (·+1) (value k (by omega))).trans kl⟩]
  unfold wilsonSpatialWindingReturn
  rw [word,List.map_append,List.map_append,first,List.prod_append,List.prod_append]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,last]
  rw [← mul_assoc,← centralNegative_comm,mul_assoc]

private theorem winding_return_continuous (d : Flat a) :
    Continuous (wilsonSpatialWindingReturn (n := n) d) := by
  have all (P : List ℕ) : Continuous (fun X : Leaf SUtwo a n =>
      (P.map fun i => X (windingLineTile d i)).prod) := by
    induction P with
    | nil => exact continuous_const
    | cons i P ih => exact (continuous_apply (windingLineTile d i)).mul ih
  exact all (List.range n.val)

/-- A measurable selector for opposite points of the centre orbit.
The real coordinate is read first, with a fixed tie rule on its
equator. -/
def positiveCentreSide (u : SUtwo.El) : Prop :=
  let q := (Orient.lift u : ℍ[ℝ])
  0 < q.re ∨ q.re = 0 ∧
    (0 < q.imI ∨ q.imI = 0 ∧
      (0 < q.imJ ∨ q.imJ = 0 ∧ 0 < q.imK))

private theorem positive_centre_side_measurable :
    MeasurableSet {u : SUtwo.El | positiveCentreSide u} := by
  let q (u : SUtwo.El) := (Orient.lift u : ℍ[ℝ])
  have qc : Continuous q := continuous_subtype_val.comp Orient.lift_cont
  have hr := Quaternion.continuous_re.comp qc
  have hi := Quaternion.continuous_imI.comp qc
  have hj := Quaternion.continuous_imJ.comp qc
  have hk := Quaternion.continuous_imK.comp qc
  exact (isOpen_lt continuous_const hr).measurableSet.union
    ((isClosed_eq hr continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const hi).measurableSet.union
        ((isClosed_eq hi continuous_const).measurableSet.inter
          ((isOpen_lt continuous_const hj).measurableSet.union
            ((isClosed_eq hj continuous_const).measurableSet.inter
              (isOpen_lt continuous_const hk).measurableSet)))))

private theorem positive_centre_side_twist (u : SUtwo.El) :
    positiveCentreSide (centralNegative*u) ↔ ¬positiveCentreSide u := by
  let q := (Orient.lift u : ℍ[ℝ])
  have neq : q ≠ 0 := by
    intro h
    have one := Orient.lift_norm u
    change ‖q‖ = 1 at one
    rw [h,norm_zero] at one
    norm_num at one
  have nz : ¬ (q.re = 0 ∧ q.imI = 0 ∧ q.imJ = 0 ∧ q.imK = 0) := by
    rintro ⟨a,b,c,d⟩
    apply neq
    ext <;> simp [a,b,c,d]
  unfold positiveCentreSide
  simp only [Orient.lift_mul,lift_centralNegative,neg_one_mul,Quaternion.re_neg,
    Quaternion.imI_neg,Quaternion.imJ_neg,Quaternion.imK_neg,neg_pos,neg_eq_zero]
  change (q.re < 0 ∨ q.re = 0 ∧ (q.imI < 0 ∨ q.imI = 0 ∧
      (q.imJ < 0 ∨ q.imJ = 0 ∧ q.imK < 0))) ↔
    ¬ (0 < q.re ∨ q.re = 0 ∧ (0 < q.imI ∨ q.imI = 0 ∧
      (0 < q.imJ ∨ q.imJ = 0 ∧ 0 < q.imK)))
  rcases lt_trichotomy q.re 0 with r|r|r
  · simp [r,not_lt.mpr r.le,ne_of_lt r]
  · simp only [r,true_and,lt_irrefl,false_or]
    rcases lt_trichotomy q.imI 0 with i|i|i
    · simp [i,not_lt.mpr i.le,ne_of_lt i]
    · simp only [i,true_and,lt_irrefl,false_or]
      rcases lt_trichotomy q.imJ 0 with j|j|j
      · simp [j,not_lt.mpr j.le,ne_of_lt j]
      · simp only [j,true_and,lt_irrefl,false_or]
        have k : q.imK ≠ 0 := fun k => nz ⟨r,i,j,k⟩
        rcases lt_or_gt_of_ne k with h|h
        · simp [h,not_lt.mpr h.le]
        · simp [h,not_lt.mpr h.le]
      · simp [j,not_lt.mpr j.le,ne_of_gt j]
    · simp [i,not_lt.mpr i.le,ne_of_gt i]
  · simp [r,not_lt.mpr r.le,ne_of_gt r]

private def windingSectorFirst (d : Flat a) (j : Fin (N+1)) (z : PairedHistory N a n) : Prop :=
  positiveCentreSide (wilsonSpatialWindingReturn d
    (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).1)

private def windingSectorSecond (d : Flat a) (j : Fin (N+1)) (z : PairedHistory N a n) : Prop :=
  positiveCentreSide (wilsonSpatialWindingReturn d
    (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).2)

/-- The two histories carry the same binary winding label on a
recorded slice. -/
def matchedWindingSector (d : Flat a) (j : Fin (N+1)) : Set (PairedHistory N a n) :=
  {z | windingSectorFirst d j z ↔ windingSectorSecond d j z}

theorem matched_winding_sector_measurable (d : Flat a) (j : Fin (N+1)) :
    MeasurableSet (matchedWindingSector (n := n) d j) := by
  classical
  have node (j : Fin (N+1)) : Measurable (fun z : PairedHistory N a n =>
      Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j) := by
    induction j using Fin.cases with
    | zero => exact measurable_fst
    | succ j => exact (measurable_pi_apply j).comp measurable_snd
  let A : Set (PairedHistory N a n) := {z | windingSectorFirst d j z}
  let B : Set (PairedHistory N a n) := {z | windingSectorSecond d j z}
  have am : MeasurableSet A :=
    ((winding_return_continuous d).measurable.comp (node j).fst) positive_centre_side_measurable
  have bm : MeasurableSet B :=
    ((winding_return_continuous d).measurable.comp (node j).snd) positive_centre_side_measurable
  have eq : matchedWindingSector (n := n) d j = (A∩B) ∪ (Aᶜ∩Bᶜ) := by
    ext z
    change (windingSectorFirst d j z ↔ windingSectorSecond d j z) ↔
      ((windingSectorFirst d j z ∧ windingSectorSecond d j z) ∨
        (¬windingSectorFirst d j z ∧ ¬windingSectorSecond d j z))
    by_cases x : windingSectorFirst d j z <;> by_cases y : windingSectorSecond d j z <;> simp [x,y]
  rw [eq]
  exact (am.inter bm).union (am.compl.inter bm.compl)

private theorem matched_winding_sector_twist (d : Flat a) (j : Fin (N+1)) :
    wilsonTwistSecondHistory d ⁻¹' matchedWindingSector (n := n) d j =
      (matchedWindingSector (n := n) d j)ᶜ := by
  classical
  ext z
  have node (j : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) (wilsonTwistSecondHistory d z).1
        (wilsonTwistSecondHistory d z).2 j =
          ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).1,
            wilsonSeamTwist d (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).2) := by
    induction j using Fin.cases <;> rfl
  change (windingSectorFirst d j (wilsonTwistSecondHistory d z) ↔
    windingSectorSecond d j (wilsonTwistSecondHistory d z)) ↔
      ¬ (windingSectorFirst d j z ↔ windingSectorSecond d j z)
  unfold windingSectorFirst windingSectorSecond
  rw [node,seam_twist_winding_return,positive_centre_side_twist]
  dsimp only
  let w := Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j
  change (positiveCentreSide (wilsonSpatialWindingReturn d w.1) ↔
    ¬positiveCentreSide (wilsonSpatialWindingReturn d w.2)) ↔
    ¬(positiveCentreSide (wilsonSpatialWindingReturn d w.1) ↔
      positiveCentreSide (wilsonSpatialWindingReturn d w.2))
  by_cases x : positiveCentreSide (wilsonSpatialWindingReturn d w.1) <;>
    by_cases y : positiveCentreSide (wilsonSpatialWindingReturn d w.2) <;>
    simp [x,y]

private theorem integral_restrict_eq_compl_of_symmetry
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (T : X → X)
    (symmetry : MeasurePreserving T μ μ) {E : Set X} (eM : MeasurableSet E)
    (swaps : T ⁻¹' E = Eᶜ) {f : X → ℝ} (fi : Integrable f μ)
    (invariant : ∀ x, f (T x) = f x) :
    (∫ x in E, f x ∂μ) = ∫ x in Eᶜ, f x ∂μ := by
  have measurable : AEStronglyMeasurable (E.indicator f) (μ.map T) := by
    rw [symmetry.map_eq]
    exact (fi.indicator eM).aestronglyMeasurable
  have m : (∫ x,(E.indicator f ∘ T) x ∂μ) = ∫ x,E.indicator f x ∂μ := by
    change (∫ x,E.indicator f (T x) ∂μ) = _
    rw [← integral_map symmetry.measurable.aemeasurable measurable,symmetry.map_eq]
  have same : E.indicator f ∘ T = Eᶜ.indicator f := by
    funext x
    have mem : T x ∈ E ↔ x ∈ Eᶜ := by
      change x ∈ T ⁻¹' E ↔ x ∈ Eᶜ
      rw [swaps]
    by_cases hx : x ∈ Eᶜ
    · have ht := mem.mpr hx
      simp only [Function.comp_apply,Set.indicator_of_mem hx,Set.indicator_of_mem ht,invariant]
    · have ht := mt mem.mp hx
      simp only [Function.comp_apply,Set.indicator_of_notMem hx,Set.indicator_of_notMem ht]
  rw [same,integral_indicator eM.compl,integral_indicator eM] at m
  exact m.symm

/-- A seam-invariant read has exactly its original mean after the
two winding labels are synchronized and the retained half is
normalized. The symmetry is applied to the physical history. -/
theorem matched_winding_sector_integral {β : ℝ} (hβ : 0 ≤ β)
    (d : Flat a) (j : Fin (N+1)) {F : PairedHistory N a n → ℝ} (Fb : BM F)
    (invariant : ∀ z, F (wilsonTwistSecondHistory d z) = F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let E := matchedWindingSector (n := n) d j
    (∫ z,F z ∂μ) = 2*∫ z in E,F z ∂μ := by
  intro μ E
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have eM := matched_winding_sector_measurable (n := n) d j
  have halves := integral_restrict_eq_compl_of_symmetry (wilsonTwistSecondHistory d)
    (wilson_twist_second_history_preserving hβ d) eM (matched_winding_sector_twist d j) Fb.int invariant
  rw [← integral_add_compl eM Fb.int,← halves]
  ring

/-- Matched and opposite winding labels each have exactly half
the native path mass. -/
theorem matched_winding_sector_mass {β : ℝ} (hβ : 0 ≤ β) (d : Flat a) (j : Fin (N+1)) :
    (wilsonStationaryPairPathLaw (a := a) (n := n) β N).real (matchedWindingSector (n := n) d j) = 1/2 := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have event := matched_winding_sector_integral (n := n) hβ d j (BM.const (1:ℝ)) (fun _ => rfl)
  simp only [integral_const,probReal_univ,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at event
  linarith only [event]

private theorem seam_twist_history_read (d : Flat a) (z : PairedHistory N a n) (v : PinnedLink N a n) :
    pinnedHistoryLink (wilsonTwistSecondHistory d z).1 (wilsonTwistSecondHistory d z).2 v =
      ((pinnedHistoryLink z.1 z.2 v).1,
        wilsonSeamSign d v.2*(pinnedHistoryLink z.1 z.2 v).2) := by
  obtain ⟨s,e⟩ := v
  induction s using Fin.cases <;> rfl

/-- Synchronization leaves every observable supported on recorded
addresses off the chosen spatial seam unchanged. -/
theorem matched_winding_sector_local_history_integral {β : ℝ} (hβ : 0 ≤ β)
    (d : Flat a) (j : Fin (N+1)) {F : PairedHistory N a n → ℝ} (Fb : BM F)
    (S : Finset (PinnedLink N a n))
    (support : ∀ x y : PairedHistory N a n,
      (∀ v ∈ S, pinnedHistoryLink x.1 x.2 v = pinnedHistoryLink y.1 y.2 v) → F x = F y)
    (openChart : ∀ v ∈ S, ¬(v.2.2 = d ∧ (v.2.1 d).val+1 = n.val)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,F z ∂μ) = 2*∫ z in matchedWindingSector d j,F z ∂μ := by
  intro μ
  apply matched_winding_sector_integral hβ d j Fb
  intro z
  apply support
  intro v hv
  rw [seam_twist_history_read]
  rcases (pinnedHistoryLink z.1 z.2 v) with ⟨x,y⟩
  simp only [wilsonSeamSign,if_neg (openChart v hv),one_mul]

/-- The exact full action still normalizes on a synchronized
winding sector whenever the native cut preserves that sector. -/
theorem matched_winding_sector_action_normalization {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (dis : Disjoint R H) (free : ∀ e : Tile a n, (0,e) ∉ R)
    (d : Flat a) (j : Fin (N+1))
    (stable : exchangeHeldFramedLinks H U R ⁻¹' matchedWindingSector d j = matchedWindingSector d j) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let E := matchedWindingSector (n := n) d j
    (∫⁻ z,ENNReal.ofReal (Real.exp (-heldFramedMaskAction β H U R z)) ∂μ.restrict E) = μ E := by
  intro μ E
  let T := exchangeHeldFramedLinks H U R
  let p (z : PairedHistory N a n) := ENNReal.ofReal (Real.exp (-heldFramedMaskAction β H U R z))
  have mp := exchange_held_framed_links_preserving hβ H U Um R
  have tilt : μ.map T = μ.withDensity p :=
    stationary_involution_exchange_map hβ T _ mp
      (exchange_held_framed_links_involutive H U R dis)
      (fun z => held_framed_mask_density hβ H U R dis free z)
  have eM := matched_winding_sector_measurable (n := n) d j
  calc
    _ = μ.withDensity p E := (withDensity_apply _ eM).symm
    _ = (μ.map T) E := by rw [tilt]
    _ = μ E := by rw [Measure.map_apply mp.measurable eM,stable]

private theorem seam_twist_other_winding (d e : Flat a) (off : e ≠ d) (X : Leaf SUtwo a n) :
    wilsonSpatialWindingReturn e (wilsonSeamTwist d X) = wilsonSpatialWindingReturn e X := by
  unfold wilsonSpatialWindingReturn
  congr 1
  apply List.map_congr_left
  intro i _
  simp [wilsonSeamTwist,wilsonSeamSign,windingLineTile,off]

private theorem other_matched_winding_sector_twist (d e : Flat a) (off : e ≠ d) (j : Fin (N+1)) :
    wilsonTwistSecondHistory d ⁻¹' matchedWindingSector (n := n) e j =
      matchedWindingSector (n := n) e j := by
  ext z
  have node (j : Fin (N+1)) :
      Fin.cons (α := fun _ => WilsonSlicePair a n) (wilsonTwistSecondHistory d z).1
        (wilsonTwistSecondHistory d z).2 j =
          ((Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).1,
            wilsonSeamTwist d (Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 j).2) := by
    induction j using Fin.cases <;> rfl
  change (windingSectorFirst e j (wilsonTwistSecondHistory d z) ↔
    windingSectorSecond e j (wilsonTwistSecondHistory d z)) ↔
      (windingSectorFirst e j z ↔ windingSectorSecond e j z)
  unfold windingSectorFirst windingSectorSecond
  rw [node,seam_twist_other_winding d e off]

/-- Synchronize any finite set of distinct spatial winding
directions at the same recorded slice. -/
def matchedWindingSectors (D : Finset (Flat a)) (j : Fin (N+1)) : Set (PairedHistory N a n) :=
  {z | ∀ d ∈ D, z ∈ matchedWindingSector d j}

private theorem matched_winding_sectors_measurable (D : Finset (Flat a)) (j : Fin (N+1)) :
    MeasurableSet (matchedWindingSectors (n := n) D j) := by
  let K (d : Flat a) : Set (PairedHistory N a n) :=
    if d ∈ D then matchedWindingSector d j else Set.univ
  have eq : matchedWindingSectors (n := n) D j = ⋂ d, K d := by
    ext z
    simp [K,matchedWindingSectors]
  rw [eq]
  apply MeasurableSet.iInter
  intro d
  by_cases h : d ∈ D <;> simp [K,h,matched_winding_sector_measurable]

set_option maxHeartbeats 950000 in
/-- Synchronizing the finite winding labels costs exactly one
binary factor per direction. All seam-invariant history
observations retain their original stationary means. -/
theorem matched_winding_sectors_integral {β : ℝ} (hβ : 0 ≤ β)
    (D : Finset (Flat a)) (j : Fin (N+1)) {F : PairedHistory N a n → ℝ} (Fb : BM F)
    (invariant : ∀ d ∈ D, ∀ z, F (wilsonTwistSecondHistory d z) = F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    (∫ z,F z ∂μ) = (2:ℝ)^D.card*∫ z in matchedWindingSectors D j,F z ∂μ := by
  classical
  intro μ
  induction D using Finset.induction_on with
  | empty =>
    have eq : matchedWindingSectors (a := a) (n := n) ∅ j = Set.univ := by
      ext z; simp [matchedWindingSectors]
    simp [eq]
  | insert d D off ih =>
    let E := matchedWindingSectors (n := n) D j
    let e := matchedWindingSector (n := n) d j
    let W := E.indicator F
    have eM := matched_winding_sector_measurable (n := n) d j
    have EM := matched_winding_sectors_measurable (n := n) D j
    have wb : BM W := by
      obtain ⟨K,cap⟩ := Fb.2
      refine ⟨Fb.1.indicator EM,max K 0,fun z => ?_⟩
      by_cases hz : z ∈ E
      · rw [show W z = F z from Set.indicator_of_mem hz _]
        exact (cap z).trans (le_max_left _ _)
      · rw [show W z = 0 from Set.indicator_of_notMem hz _,abs_zero]
        exact le_max_right _ _
    have held : ∀ z, z ∈ E ↔ wilsonTwistSecondHistory d z ∈ E := by
      intro z
      change (∀ e ∈ D,z ∈ matchedWindingSector e j) ↔
        ∀ e ∈ D,wilsonTwistSecondHistory d z ∈ matchedWindingSector e j
      have step (e) (he : e ∈ D) :
          wilsonTwistSecondHistory d z ∈ matchedWindingSector e j ↔ z ∈ matchedWindingSector e j := by
        change z ∈ wilsonTwistSecondHistory d ⁻¹' matchedWindingSector e j ↔ _
        rw [other_matched_winding_sector_twist d e (fun eq => off (eq ▸ he)) j]
      exact ⟨fun h e he => (step e he).mpr (h e he),fun h e he => (step e he).mp (h e he)⟩
    have stable (z) : W (wilsonTwistSecondHistory d z) = W z := by
      by_cases hz : z ∈ E
      · simp only [W,Set.indicator_of_mem hz,Set.indicator_of_mem ((held z).mp hz),
          invariant d (Finset.mem_insert_self _ _) z]
      · simp only [W,Set.indicator_of_notMem hz,Set.indicator_of_notMem (mt (held z).mpr hz)]
    have split := matched_winding_sector_integral hβ d j wb stable
    have pred := ih (fun e he => invariant e (Finset.mem_insert_of_mem he))
    have enew : matchedWindingSectors (n := n) (insert d D) j = E ∩ e := by
      ext z
      change (∀ e ∈ insert d D,z ∈ matchedWindingSector e j) ↔
        (∀ e ∈ D,z ∈ matchedWindingSector e j) ∧ z ∈ matchedWindingSector d j
      simp only [Finset.forall_mem_insert,and_comm]
    change (∫ z,W z ∂μ) = 2*∫ z in e,W z ∂μ at split
    change (∫ z,E.indicator F z ∂μ) = 2*∫ z in e,E.indicator F z ∂μ at split
    rw [integral_indicator EM,integral_indicator EM,Measure.restrict_restrict EM] at split
    rw [pred,split,enew,Finset.card_insert_of_notMem off,pow_succ]
    ring

/-- The recording slice can be held outside the active cut. The
matched winding labels then stay fixed under the physical
exchange, including its change of frame. -/
theorem matched_winding_sector_stable_under_held_cut
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (dis : Disjoint R H) (d : Flat a) (s : Fin (N+1))
    (outside : ∀ e : Tile a n, (s,e) ∉ R) :
    exchangeHeldFramedLinks H U R ⁻¹' matchedWindingSector d s = matchedWindingSector d s := by
  ext z
  let u := U ((joinStationaryShell H).symm z).1
  let q := repaintPairedHistory u⁻¹ z
  let w := exchangeHeldFramedLinks H U R z
  have shaped : repaintPairedHistory u⁻¹ w = (q.1,exchangePinnedHistory R q.2) :=
    exchange_held_framed_links_in_frame H U R dis z
  have linkEq (e : Tile a n) :
      pinnedHistoryLink w.1 w.2 (s,e) = pinnedHistoryLink z.1 z.2 (s,e) := by
    have qeq : pinnedHistoryLink (repaintPairedHistory u⁻¹ w).1 (repaintPairedHistory u⁻¹ w).2 (s,e) =
        pinnedHistoryLink q.1 q.2 (s,e) := by
      rw [shaped]
      induction s using Fin.cases with
      | zero => rfl
      | succ i =>
        have off := outside e
        change ((exchangePinnedHistory R q.2 i).1 e,(exchangePinnedHistory R q.2 i).2 e) =
          ((q.2 i).1 e,(q.2 i).2 e)
        simp [exchangePinnedHistory,Replica.exch,off]
    change _ = pinnedHistoryLink (repaintPairedHistory u⁻¹ z).1 (repaintPairedHistory u⁻¹ z).2 (s,e) at qeq
    rw [repaint_native_pair_link,repaint_native_pair_link] at qeq
    have same₁ := congrArg Prod.fst qeq
    have same₂ := congrArg Prod.snd qeq
    exact Prod.ext same₁ (mul_left_cancel (mul_right_cancel same₂))
  have same : (Fin.cons (α := fun _ => WilsonSlicePair a n) w.1 w.2 s) =
      Fin.cons (α := fun _ => WilsonSlicePair a n) z.1 z.2 s :=
    Prod.ext (funext fun e => congrArg Prod.fst (linkEq e))
      (funext fun e => congrArg Prod.snd (linkEq e))
  change (windingSectorFirst d s w ↔ windingSectorSecond d s w) ↔
      (windingSectorFirst d s z ↔ windingSectorSecond d s z)
  unfold windingSectorFirst windingSectorSecond
  rw [same]

private theorem matched_winding_sectors_stable_under_held_cut
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n)
    (dis : Disjoint R H) (D : Finset (Flat a)) (s : Fin (N+1))
    (outside : ∀ e : Tile a n, (s,e) ∉ R) :
    exchangeHeldFramedLinks H U R ⁻¹' matchedWindingSectors D s = matchedWindingSectors D s := by
  ext z
  change (∀ d ∈ D, exchangeHeldFramedLinks H U R z ∈ matchedWindingSector d s) ↔
    ∀ d ∈ D, z ∈ matchedWindingSector d s
  have each (d : Flat a) : exchangeHeldFramedLinks H U R z ∈ matchedWindingSector d s ↔
      z ∈ matchedWindingSector d s := by
    change z ∈ exchangeHeldFramedLinks H U R ⁻¹' matchedWindingSector d s ↔ _
    rw [matched_winding_sector_stable_under_held_cut H R U dis d s outside]
  exact ⟨fun h d hd => (each d).mp (h d hd),fun h d hd => (each d).mpr (h d hd)⟩

set_option maxHeartbeats 1150000 in
/-- The exact ordered odds comparison can run on synchronized
winding sectors. It uses the original undivided actions, with
the recording slice kept outside each exchange. -/
theorem synchronized_winding_held_cut_identity {β : ℝ} (hβ : 0 ≤ β)
    (H : Finset (PinnedLink N a n)) (R : ℕ → Finset (PinnedLink N a n))
    (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (D : Finset (Flat a)) (s : Fin (N+1)) (M : ℕ)
    (dis : ∀ k < M, Disjoint (R k) H)
    (free : ∀ k < M, ∀ e : Tile a n, (0,e) ∉ R k)
    (outside : ∀ k < M, ∀ e : Tile a n, (s,e) ∉ R k)
    (earlier : ∀ i k, i < k → k < M → ∀ z, heldFramedMaskAction β H U (R i)
      (exchangeHeldFramedLinks H U (R k) z) = heldFramedMaskAction β H U (R i) z)
    (F : PairedHistory N a n → ℝ) (Fb : BM F)
    (odd : ∀ k < M, ∀ z, F (exchangeHeldFramedLinks H U (R k) z) = -F z)
    (invariant : ∀ d ∈ D, ∀ z, F (wilsonTwistSecondHistory d z) = F z) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let E := matchedWindingSectors (n := n) D s
    (∫ z,F z ∂μ) = (2:ℝ)^D.card*∫ z in E,F z*
      (∏ k ∈ Finset.range M,contourOdds (heldFramedMaskAction β H U (R k) z)) ∂μ := by
  classical
  intro μ E
  let W := E.indicator F
  let A k := heldFramedMaskAction β H U (R k)
  let T k := exchangeHeldFramedLinks H U (R k)
  have eM : MeasurableSet E := matched_winding_sectors_measurable D s
  have Wb : BM W := by
    obtain ⟨K,hK⟩ := Fb.2
    refine ⟨Fb.1.indicator eM,max K 0,fun z => ?_⟩
    by_cases yes : z ∈ E
    · rw [show W z = F z from Set.indicator_of_mem yes _]
      exact (hK z).trans (le_max_left _ _)
    · rw [show W z = 0 from Set.indicator_of_notMem yes _,abs_zero]
      exact le_max_right _ _
  have Wodd (k) (hk : k < M) (z) : W (T k z) = -W z := by
    have same : (T k z) ∈ E ↔ z ∈ E := by
      change z ∈ (T k) ⁻¹' E ↔ z ∈ E
      rw [matched_winding_sectors_stable_under_held_cut H (R k) U (dis k hk) D s (outside k hk)]
    by_cases yes : z ∈ E
    · simp only [W,Set.indicator_of_mem yes,Set.indicator_of_mem (same.mpr yes)]
      exact odd k hk z
    · simp only [W,Set.indicator_of_notMem yes,Set.indicator_of_notMem (mt same.mp yes),neg_zero]
  have native := wilson_stationary_ordered_odd_read_identity hβ M A T
    (fun k _ => (held_framed_mask_action_bm hβ H U Um (R k)).1)
    (fun k _ => exchange_held_framed_links_preserving hβ H U Um (R k))
    (fun k hk => exchange_held_framed_links_involutive H U (R k) (dis k hk))
    (fun k hk z => held_framed_mask_density hβ H U (R k) (dis k hk) (free k hk) z)
    earlier W Wb Wodd
  have eq (z) : W z*(∏ k ∈ Finset.range M,contourOdds (A k z)) =
      E.indicator (fun w => F w*(∏ k ∈ Finset.range M,contourOdds (A k w))) z := by
    by_cases yes : z ∈ E <;> simp [W,yes]
  change (∫ z,E.indicator F z ∂μ) = ∫ z,W z*(∏ k ∈ Finset.range M,contourOdds (A k z)) ∂μ at native
  simp_rw [eq] at native
  rw [integral_indicator eM,integral_indicator eM] at native
  exact (matched_winding_sectors_integral hβ D s Fb invariant).trans (congrArg ((2:ℝ)^D.card*·) native)

private theorem native_travel_twist_off_seam (d : Flat a)
    (z : PairedHistory N a n) (b : Site n) (w : Walk)
    (recorded : ∀ l ∈ returnReadLinks b w, (l.1 a).val < N+1)
    (openChart : ∀ l ∈ returnReadLinks b w,
      ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = n.val)) :
    let w' := wilsonTwistSecondHistory d z
    travel (HeldShellForest.nativeHistoryLinks w'.1 w'.2) b w =
      travel (HeldShellForest.nativeHistoryLinks z.1 z.2) b w := by
  intro w'
  let X := HeldShellForest.nativeHistoryLinks w'.1 w'.2
  let Y := HeldShellForest.nativeHistoryLinks z.1 z.2
  have all (l) (hl : l ∈ returnReadLinks b w) : X l = Y l := by
    by_cases axial : l.2 = a
    · have address : l = (l.1,a) := Prod.ext rfl axial
      rw [address]
      exact (fine_history_time_read w' l.1).trans (fine_history_time_read z l.1).symm
    · let v := wilsonFineHistoryAddress l axial (recorded l hl)
      have changed : wilsonSeamSign d v.2 = 1 := by
        have off : ¬(v.2.2 = d ∧ (v.2.1 d).val+1 = n.val) := by
          intro h
          exact openChart l hl ⟨congrArg Subtype.val h.1,h.2⟩
        simp [wilsonSeamSign,off]
      calc
        _ = pinnedHistoryLink w'.1 w'.2 v := fine_history_spatial_read w' l axial (recorded l hl)
        _ = pinnedHistoryLink z.1 z.2 v := by
          rw [seam_twist_history_read,changed,one_mul]
        _ = _ := (fine_history_spatial_read z l axial (recorded l hl)).symm
  clear recorded openChart
  induction w generalizing b with
  | nil => rfl
  | cons s w ih =>
    have head := all (s.used b) (List.mem_cons_self ..)
    change HeldShellForest.nativeHistoryLinks w'.1 w'.2 (s.used b) =
      HeldShellForest.nativeHistoryLinks z.1 z.2 (s.used b) at head
    have next := ih (b+s.vec) (fun l hl => all l (List.mem_cons_of_mem _ hl))
    simp only [travel,next,Step.read]
    split <;> rw [head]

private theorem refined_slice_read_twist_off_seam (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (d : Flat a) (s : Fin (N+1))
    (S : Finset (Tile a n)) (f : Leaf SUtwo a n → ℝ)
    (localRead : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (recorded : ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1)
    (openChart : ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2,
        ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = nf.val))
    (z : PairedHistory Nf a nf) :
    let π := refinedWilsonHistory (N := N) sigma m t b
    let x := recordedHistorySlice (π (wilsonTwistSecondHistory d z)) s
    let y := recordedHistorySlice (π z) s
    (f x.1,f x.2) = (f y.1,f y.2) := by
  intro π x y
  let w := wilsonTwistSecondHistory d z
  have eq (e : Tile a n) (he : e ∈ S) :
      (x.1 e,x.2 e) = (y.1 e,y.2 e) := by
    have left := refined_wilson_history_link_read (N := N) sigma m t b w (s,e)
    have right := refined_wilson_history_link_read (N := N) sigma m t b z (s,e)
    let route := refinedWilsonReadRoute sigma m t b nf (s,e)
    have same := native_travel_twist_off_seam d z route.1 route.2 (recorded e he) (openChart e he)
    have data := left.trans (same.trans right.symm)
    induction s using Fin.cases <;> exact data
  exact Prod.ext (localRead _ _ (fun e he => congrArg Prod.fst (eq e he)))
    (localRead _ _ (fun e he => congrArg Prod.snd (eq e he)))

/-- The actual refined physical readout is unchanged by a seam
twist when all supported ordered occurrences stay in the open
spatial chart. -/
theorem refined_wilson_pair_readout_twist_off_seam (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (d : Flat a) (s u : Fin (N+1))
    (S D : Finset (Tile a n)) (f g : Leaf SUtwo a n → ℝ)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (recordS : ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1)
    (recordD : ∀ e ∈ D, let route := refinedWilsonReadRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1)
    (openS : ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2,
        ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = nf.val))
    (openD : ∀ e ∈ D, let route := refinedWilsonReadRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks route.1 route.2,
        ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = nf.val))
    (z : PairedHistory Nf a nf) :
    refinedWilsonPairReadout sigma m t b s u f g (wilsonTwistSecondHistory d z) =
      refinedWilsonPairReadout sigma m t b s u f g z := by
  have xs := refined_slice_read_twist_off_seam sigma m t b d s S f fLocal recordS openS z
  have ys := refined_slice_read_twist_off_seam sigma m t b d u D g gLocal recordD openD z
  exact congrArg₂ (fun (x y : ℝ × ℝ) => (x.1-x.2)*(y.1-y.2)) xs ys

/-- An ordinary vertex repaint conjugates the whole winding
return by the repaint at its starting row. -/
theorem wilson_spatial_winding_repaint (d : Flat a) (X : Leaf SUtwo a n) (u : Thread SUtwo a n) :
    wilsonSpatialWindingReturn d (repaint a X u) =
      u 0*wilsonSpatialWindingReturn d X*(u 0)⁻¹ := by
  let row (i : ℕ) : Row a n := Pi.single d (i:Per n)
  have step (i : ℕ) : forward a (row i) d = row (i+1) := by
    funext q
    by_cases h : q = d
    · subst q
      simp [forward,row,Nat.cast_succ]
    · simp [forward,row,h]
  have h0 : row 0 = 0 := by simp [row]
  have telescopes (m : ℕ) :
      ((List.range m).map fun i => repaint a X u (windingLineTile d i)).prod =
        u 0*((List.range m).map fun i => X (windingLineTile d i)).prod*(u (row m))⁻¹ := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [List.range_succ,List.map_append,List.map_append,List.prod_append,List.prod_append]
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ih]
      have read : repaint a X u (windingLineTile d m) =
          u (row m)*X (windingLineTile d m)*(u (row (m+1)))⁻¹ := by
        unfold repaint
        rw [show (windingLineTile d m).1 = row m from rfl,
          show (windingLineTile d m).2 = d from rfl,step]
      rw [read]
      group
  have closed : row n.val = 0 := by simp [row]
  unfold wilsonSpatialWindingReturn
  rw [telescopes,closed]

/-- A nonzero-real winding label is unchanged by an ordinary
vertex gauge. The seam twist instead reverses it. -/
theorem winding_centre_side_of_repaint {d : Flat a} (X : Leaf SUtwo a n) (u : Thread SUtwo a n)
    (regular : (Orient.lift (wilsonSpatialWindingReturn d X) : ℍ[ℝ]).re ≠ 0) :
    positiveCentreSide (wilsonSpatialWindingReturn d (repaint a X u)) ↔
      positiveCentreSide (wilsonSpatialWindingReturn d X) := by
  let w := wilsonSpatialWindingReturn d X
  have price := SUtwo.price_conj (u 0) w
  have real (g : SUtwo.El) : SUtwo.price g = 1-(Orient.lift g : ℍ[ℝ]).re := by
    simpa only [Orient.Φ_lift] using Bridge.price_Φ (Orient.lift g)
  simp only [real] at price
  have re : (Orient.lift (u 0*w*(u 0)⁻¹) : ℍ[ℝ]).re = (Orient.lift w : ℍ[ℝ]).re := by
    linarith only [price]
  have side (g : SUtwo.El) (nz : (Orient.lift g : ℍ[ℝ]).re ≠ 0) :
      positiveCentreSide g ↔ 0 < (Orient.lift g : ℍ[ℝ]).re :=
    ⟨fun h => h.elim id (fun q => (nz q.1).elim),Or.inl⟩
  have regular' : (Orient.lift (u 0*w*(u 0)⁻¹) : ℍ[ℝ]).re ≠ 0 := fun eq =>
    regular (re.symm.trans eq)
  rw [wilson_spatial_winding_repaint]
  change positiveCentreSide (u 0*w*(u 0)⁻¹) ↔ positiveCentreSide w
  rw [side _ regular',side _ regular,re]

/-- Even a complete vertex frame cannot absorb the seam twist.
It changes the winding of the flat identity history. -/
theorem seam_twist_identity_not_repaint (d : Flat a) (u : Thread SUtwo a n) :
    wilsonSeamTwist d (1:Leaf SUtwo a n) ≠ repaint a (1:Leaf SUtwo a n) u := by
  intro eq
  have wind := congrArg (wilsonSpatialWindingReturn d) eq
  rw [seam_twist_winding_return,wilson_spatial_winding_repaint] at wind
  have trivial : wilsonSpatialWindingReturn d (1:Leaf SUtwo a n) = 1 := by
    simp [wilsonSpatialWindingReturn,List.map_const']
  rw [trivial,mul_one,mul_one,mul_inv_cancel] at wind
  have lift := congrArg (fun g : SUtwo.El => (Orient.lift g : ℍ[ℝ]).re) wind
  rw [lift_centralNegative,Orient.lift_one] at lift
  norm_num at lift

/-- Synchronizing the three spatial centre labels retains one
eighth of the original stationary path mass. -/
theorem all_matched_winding_sectors_mass {β : ℝ} (hβ : 0 ≤ β) (j : Fin (N+1)) :
    (wilsonStationaryPairPathLaw (a := a) (n := n) β N).real
      (matchedWindingSectors (Finset.univ : Finset (Flat a)) j) = 1/8 := by
  let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  have h := matched_winding_sectors_integral (n := n) hβ (Finset.univ : Finset (Flat a)) j
    (BM.const (1:ℝ)) (fun _ _ _ => rfl)
  simp only [Finset.card_univ,card_flat,integral_const,probReal_univ,
    measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at h
  linarith only [h]

/-- Evaluate the original physical two-point covariance on the
matched winding histories. The ordered fine paths used by the
observables stay off each synchronized seam. -/
theorem refined_wilson_covariance_matched_winding
    {β : ℝ} (hβ : 0 ≤ β) (sigma : PisotSpec.Subst 4) (m : ℕ) (t : Cover)
    (b : Row a n) {nf : Side} {Nf : ℕ} (dirs : Finset (Flat a))
    (anchor : Fin (Nf+1)) (s u : Fin (N+1))
    (S D : Finset (Tile a n)) (f g : Leaf SUtwo a n → ℝ) (fb : BM f) (gb : BM g)
    (fLocal : ∀ X Y, (∀ e ∈ S, X e = Y e) → f X = f Y)
    (gLocal : ∀ X Y, (∀ e ∈ D, X e = Y e) → g X = g Y)
    (recordS : ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1)
    (recordD : ∀ e ∈ D, let route := refinedWilsonReadRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks route.1 route.2, (l.1 a).val < Nf+1)
    (openS : ∀ d ∈ dirs, ∀ e ∈ S, let route := refinedWilsonReadRoute sigma m t b nf (s,e)
      ∀ l ∈ returnReadLinks route.1 route.2,
        ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = nf.val))
    (openD : ∀ d ∈ dirs, ∀ e ∈ D, let route := refinedWilsonReadRoute sigma m t b nf (u,e)
      ∀ l ∈ returnReadLinks route.1 route.2,
        ¬(l.2 = d.val ∧ (l.1 d.val).val+1 = nf.val)) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := nf) β Nf
    let E := matchedWindingSectors (n := nf) dirs anchor
    refinedWilsonCovariance β sigma m t b nf Nf s u f g =
      ((2:ℝ)^dirs.card / 2)*∫ z in E,refinedWilsonPairReadout sigma m t b s u f g z ∂μ := by
  intro μ E
  let F := refinedWilsonPairReadout (nf := nf) (Nf := Nf) sigma m t b s u f g
  have invariant (d) (hd : d ∈ dirs) (z) : F (wilsonTwistSecondHistory d z) = F z :=
    refined_wilson_pair_readout_twist_off_seam sigma m t b d s u S D f g
      fLocal gLocal recordS recordD (openS d hd) (openD d hd) z
  have sync := matched_winding_sectors_integral hβ dirs anchor
    (refined_wilson_pair_readout_bm sigma m t b s u f g fb gb) invariant
  have physical := refined_wilson_pair_readout_covariance hβ sigma m t b nf Nf s u f g fb gb
  change (∫ z,F z ∂μ) = _ at sync physical
  change _ = ((2:ℝ)^dirs.card / 2)*∫ z in E,F z ∂μ
  linarith only [sync,physical]

set_option maxHeartbeats 1000000 in
/-- The signed reference mean on synchronized histories is enough
to control the absolute mean on those same histories. The action
is the original fine Wilson log likelihood. -/
theorem matched_winding_sectors_abs_action_le_signed {β : ℝ} (hβ : 0 ≤ β)
    (H R : Finset (PinnedLink N a n)) (U : ShellInteriorField H → Thread SUtwo a n) (Um : Measurable U)
    (dis : Disjoint R H) (free : ∀ e : Tile a n, (0,e) ∉ R)
    (D : Finset (Flat a)) (s : Fin (N+1)) (outside : ∀ e : Tile a n, (s,e) ∉ R) :
    let μ := wilsonStationaryPairPathLaw (a := a) (n := n) β N
    let E := matchedWindingSectors (n := n) D s
    let A := heldFramedMaskAction β H U R
    (∫ z in E,|A z| ∂μ) ≤ (∫ z in E,A z ∂μ)+2*Real.exp (-1)*μ.real E := by
  intro μ E A
  let _ : IsProbabilityMeasure μ := wilson_stationary_pair_path_probability hβ N
  let T := exchangeHeldFramedLinks H U R
  let W (z : PairedHistory N a n) := Real.exp (-A z)
  let p (z : PairedHistory N a n) := ENNReal.ofReal (W z)
  have eM : MeasurableSet E := matched_winding_sectors_measurable D s
  have stable : T ⁻¹' E = E := matched_winding_sectors_stable_under_held_cut H R U dis D s outside
  have mp := exchange_held_framed_links_preserving hβ H U Um R
  have tilt : μ.map T = μ.withDensity p :=
    stationary_involution_exchange_map hβ T A mp
      (exchange_held_framed_links_involutive H U R dis)
      (fun z => held_framed_mask_density hβ H U R dis free z)
  have aB := held_framed_mask_action_bm hβ H U Um R
  have pM : Measurable p := aB.1.neg.exp.ennreal_ofReal
  have norm : ∫⁻ z,p z ∂μ.restrict E = μ E := by
    rw [← withDensity_apply _ eM,← tilt,Measure.map_apply mp.measurable eM,stable]
  have mass : ∫ z in E,W z ∂μ = μ.real E := by
    have change' := integral_toReal (μ := μ.restrict E) pM.aemeasurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    simp_rw [show ∀ z, (p z).toReal = W z from fun _ => ENNReal.toReal_ofReal (Real.exp_nonneg _),norm] at change'
    exact change'
  have wB : BM W := by
    obtain ⟨K,cap⟩ := aB.2
    refine ⟨aB.1.neg.exp,Real.exp K,fun z => ?_⟩
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((neg_le_abs _).trans (cap z))
  have ai : Integrable A (μ.restrict E) := aB.int.mono_measure Measure.restrict_le_self
  have wi : Integrable W (μ.restrict E) := wB.int.mono_measure Measure.restrict_le_self
  have point (z : PairedHistory N a n) : |A z| ≤ A z+(2*Real.exp (-1))*W z := by
    by_cases h : 0 ≤ A z
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (by dsimp [W]; positivity)
    · rw [abs_of_neg (lt_of_not_ge h)]
      have q := Real.add_one_le_exp (-A z-1)
      rw [Real.exp_sub,div_eq_mul_inv,← Real.exp_neg] at q
      unfold W
      linarith only [q]
  have cmp := integral_mono ai.abs (ai.add (wi.const_mul (2*Real.exp (-1)))) point
  change (∫ z in E,|A z| ∂μ) ≤ ∫ z in E,A z+(2*Real.exp (-1))*W z ∂μ at cmp
  rwa [integral_add ai (wi.const_mul _),integral_const_mul,mass] at cmp

end

end Foundations.Substitutions.WilsonTick
