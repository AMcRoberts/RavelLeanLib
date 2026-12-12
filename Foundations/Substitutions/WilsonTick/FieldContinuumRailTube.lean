import Foundations.Substitutions.WilsonTick.ReturnRefinement

/-! A fixed-width neighbourhood of a positive reference rail is
closed under the coordinate segments used to select its frame. -/

namespace Foundations.Substitutions.WilsonTick

open YM YM.Lattice YM.Wilson YM.Slice YM.Next.Foundations
open PisotSpec.Subst PisotSpec.OrderedResidueSupport
open scoped BigOperators

noncomputable section

/-- Integer taxicab distance in the same four-axis cover as the
ordered Wilson refinement. -/
def railDistance (x y : Cover) : ℤ := ∑ d : Axis, |x d-y d|

private theorem rail_distance_symm (x y : Cover) : railDistance x y = railDistance y x := by
  unfold railDistance
  exact Finset.sum_congr rfl fun d _ => abs_sub_comm _ _

private theorem rail_distance_triangle (x y z : Cover) :
    railDistance x z ≤ railDistance x y + railDistance y z := by
  unfold railDistance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => abs_sub_le _ _ _

/-- The fixed reference prefix at the level of a cover vertex. -/
def railReference (b : Cover) (w : List Axis) (x : Cover) : Cover :=
  b+cut w ((coverStripLayer b x).min w.length)

private theorem rail_cut_mono (w : List Axis) {s t : ℕ} (le : s ≤ t) (a : Axis) :
    cut w s a ≤ cut w t a := by
  unfold cut ab
  have h : (w.take t).take s = w.take s := by rw [List.take_take,Nat.min_eq_left le]
  have e := List.take_append_drop s (w.take t)
  have hc := congrArg (fun l : List Axis => l.count a) e
  rw [List.count_append,h] at hc
  exact_mod_cast (by omega : (w.take s).count a ≤ (w.take t).count a)

private theorem rail_reference_coordinates (b : Cover) (w : List Axis)
    {s t : ℕ} (le : s ≤ t) (late : t ≤ w.length) :
    railDistance (b+cut w s) (b+cut w t) = (t:ℤ)-s := by
  unfold railDistance
  have term (d : Axis) : |(b+cut w s) d-(b+cut w t) d| = cut w t d-cut w s d := by
    change |b d+cut w s d-(b d+cut w t d)| = _
    rw [show b d+cut w s d-(b d+cut w t d) = cut w s d-cut w t d by ring,
      abs_of_nonpos (sub_nonpos.mpr (rail_cut_mono w le d))]
    ring
  simp_rw [term]
  have total (j : ℕ) (hj : j ≤ w.length) : (∑ d : Axis,cut w j d) = (j:ℤ) := by
    simpa only [Pi.one_apply,one_mul] using PisotSpec.LevelBalance.total_cut w j hj
  rw [Finset.sum_sub_distrib,total t late,total s (le.trans late)]

/-- Moving between cover vertices moves the chosen rail references
by at most the physical taxicab distance between the vertices. -/
theorem rail_reference_distance_le (b : Cover) (w : List Axis) (x y : Cover) :
    railDistance (railReference b w x) (railReference b w y) ≤ railDistance x y := by
  let level (z : Cover) : ℤ := ∑ d : Axis, (z d-b d)
  let K (z : Cover) := (level z).toNat.min w.length
  have eq (z : Cover) : railReference b w z = b+cut w (K z) := rfl
  have bound : |level x-level y| ≤ railDistance x y := by
    unfold level railDistance
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun d _ => by
      rw [show x d-b d-(y d-b d) = x d-y d by ring])
  have clip (v : ℤ) : ((v.toNat.min w.length:ℕ):ℤ) = min (max v 0) (w.length:ℤ) := by
    by_cases hv : 0 ≤ v
    · rw [max_eq_left hv]
      rw [Nat.cast_min,Int.toNat_of_nonneg hv]
    · simp [Int.toNat_of_nonpos (le_of_not_ge hv),max_eq_right (le_of_not_ge hv)]
  have clipGe (u v : ℤ) :
      (((v.toNat.min w.length):ℕ):ℤ) - ((u.toNat.min w.length:ℕ):ℤ) ≤ |u-v| := by
    rw [clip,clip]
    by_cases uv : u-v ≤ 0
    · rw [abs_of_nonpos uv]
      omega
    · rw [abs_of_nonneg (le_of_lt (lt_of_not_ge uv))]
      omega
  rw [eq x,eq y]
  rcases le_total (K x) (K y) with h|h
  · rw [rail_reference_coordinates b w h (Nat.min_le_right _ _)]
    exact (clipGe (level x) (level y)).trans bound
  · rw [rail_distance_symm,rail_reference_coordinates b w h (Nat.min_le_right _ _)]
    exact (clipGe (level y) (level x)).trans (by rwa [abs_sub_comm])
 
/-- Taking a coordinate segment from a read to its reference does
not enlarge the tube. The statement allows any order of coordinate
updates, including the gauge connector used by the rail. -/
theorem rail_tube_contains_coordinate_segment
    (b : Cover) (w : List Axis) {x z : Cover}
    (segment : ∀ d, min (x d) (railReference b w x d) ≤ z d ∧
      z d ≤ max (x d) (railReference b w x d)) :
    railDistance z (railReference b w z) ≤ railDistance x (railReference b w x) := by
  let y := railReference b w x
  have fill : railDistance z y + railDistance x z = railDistance x y := by
    unfold railDistance
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    obtain ⟨lo,hi⟩ := segment d
    change min (x d) (y d) ≤ z d at lo
    change z d ≤ max (x d) (y d) at hi
    rcases le_total (x d) (y d) with h|h
    · rw [min_eq_left h] at lo
      rw [max_eq_right h] at hi
      rw [abs_of_nonpos (sub_nonpos.mpr hi),abs_of_nonpos (sub_nonpos.mpr lo),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h] at lo
      rw [max_eq_left h] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr lo),abs_of_nonneg (sub_nonneg.mpr hi),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have cost : railDistance y (railReference b w z) ≤ railDistance x z :=
    rail_reference_distance_le b w x z
  exact (rail_distance_triangle z y (railReference b w z)).trans
    ((add_le_add le_rfl cost).trans_eq fill)

private def tubeCoordinateSegment (d : Axis) (x : ℤ) : Walk :=
  List.replicate x.toNat (posDir d) ++ List.replicate (-x).toNat (negDir d)

/-- The coordinate connector appearing in the Wilson rail frame. -/
def railConnector (x y : Cover) : Walk :=
  tubeCoordinateSegment 0 (y 0-x 0) ++ tubeCoordinateSegment 1 (y 1-x 1) ++
  tubeCoordinateSegment 2 (y 2-x 2) ++ tubeCoordinateSegment 3 (y 3-x 3)

private theorem tube_segment_displacement (d e : Axis) (x : ℤ) :
    signedAxisDisplacement (tubeCoordinateSegment d x) e = if d = e then x else 0 := by
  by_cases h : d = e
  · subst e
    simp only [tubeCoordinateSegment,signedAxisDisplacement,List.count_append,List.count_replicate,
      posDir,negDir,Step.mk.injEq,beq_iff_eq,true_and, Bool.false_eq_true, Bool.true_eq_false,
      if_true,if_false,add_zero,zero_add]
    omega
  · simp [tubeCoordinateSegment,signedAxisDisplacement,List.count_replicate,posDir,negDir,h]

private theorem tube_displacement_append (p q : Walk) (d : Axis) :
    signedAxisDisplacement (p++q) d = signedAxisDisplacement p d + signedAxisDisplacement q d := by
  simp [signedAxisDisplacement,List.count_append]
  ring

theorem rail_connector_stop (x y : Cover) : stop x (railConnector x y) = y := by
  funext d
  rw [cover_signed_stop]
  fin_cases d <;> simp [railConnector,tube_displacement_append,tube_segment_displacement]

private theorem tube_segment_len (d : Axis) (x : ℤ) :
    (((tubeCoordinateSegment d x).length):ℤ) = |x| := by
  simp only [tubeCoordinateSegment,List.length_append,List.length_replicate,Nat.cast_add]
  by_cases h : 0 ≤ x
  · rw [Int.toNat_of_nonpos (neg_nonpos.mpr h),Int.toNat_of_nonneg h,abs_of_nonneg h]
    simp
  · have h' : x ≤ 0 := le_of_not_ge h
    rw [Int.toNat_of_nonpos h',Int.toNat_of_nonneg (neg_nonneg.mpr h'),abs_of_nonpos h']
    simp

theorem rail_connector_length (x y : Cover) :
    ((railConnector x y).length:ℤ) = railDistance x y := by
  unfold railConnector railDistance
  simp only [List.length_append,Nat.cast_add,tube_segment_len,Fin.sum_univ_four]
  simp only [abs_sub_comm]

private theorem rail_cut_step (w : List Axis) (b : Cover)
    (i : ℕ) (hi : i < w.length) : b+cut w (i+1) = b+cut w i+step (w.getD i 0) := by
  have take : w.take (i+1) = w.take i ++ [w[i]] := by
    rw [List.take_add_one,List.getElem?_eq_getElem hi]
    rfl
  have one : ab [w[i]] = step w[i] := by
    funext j
    by_cases h : j = w[i]
    · rw [h]
      simp [ab,step_apply]
    · simp [ab,step_apply,h,Ne.symm h]
  simp only [cut,take,ab_append,one,add_assoc,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem positive_rail_stop (x : Cover) (w : List Axis) (i : Axis) :
    stop x (positiveWalk w) i = x i+(w.count i:ℤ) := by
  induction w generalizing x with
  | nil => simp [positiveWalk,stop]
  | cons a w ih =>
    change stop (x+(posDir a).vec) (positiveWalk w) i = _
    rw [Step.vec_pos,ih,Pi.add_apply,step_apply,List.count_cons]
    by_cases e : a = i
    · subst a
      simp only [if_true,beq_self_eq_true,Nat.cast_add,Nat.cast_one]
      abel
    · simp [e,Ne.symm e]

set_option maxHeartbeats 1100000 in
/-- Away from the end layers, an off-rail link in the fixed tube reads
one short closed return in the reference gauge. The loop uses only
the two local connectors, the link, and one reference step. -/
theorem rail_tube_link_has_local_return (b x : Cover) (w : List Axis)
    (d : Axis) (B : ℕ) (positive : 0 ≤ ∑ e : Axis, (x-b) e)
    (inside : coverStripLayer b x < w.length)
    (left : railDistance (railReference b w x) x ≤ B)
    (right : railDistance (railReference b w (x+step d)) (x+step d) ≤ B) :
    ∃ (r : Cover) (p : Walk), stop r p = r ∧ p.length ≤ 2*B+2 ∧
      ∀ U : CoverConfig SUtwo,
        SUtwo.price (Lattice.gauge (wilsonStripFrame U b w) U (x,d)) =
          SUtwo.price (travel U r p) := by
  let i := coverStripLayer b x
  let j := w.getD i 0
  let y := b+cut w i
  let y' := b+cut w (i+1)
  let x' := x+step d
  have nextLayer : coverStripLayer b x' = i+1 := by
    have h : (∑ e : Axis, (x'-b) e) = (∑ e : Axis, (x-b) e)+1 := by
      dsimp only [x']
      have stepSum : (∑ e : Axis, (step d : Cover) e) = 1 := by simp [step]
      rw [← stepSum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by
        change x e+step d e-b e = x e-b e+step d e
        ring
    unfold coverStripLayer
    rw [h]
    change ((∑ e : Axis, (x-b) e)+1).toNat = ((∑ e : Axis, (x-b) e)).toNat + 1
    omega
  have yStep : y'=y+step j := rail_cut_step w b i inside
  have first : railReference b w x = y :=
    congrArg (fun k => b+cut w k) (Nat.min_eq_left inside.le)
  have second : railReference b w x' = y' := by
    unfold railReference y'
    rw [nextLayer]
    exact congrArg (fun k => b+cut w k) (Nat.min_eq_left inside)
  let l := railConnector y x
  let r := railConnector y' x'
  let P := ((l++[posDir d])++reverse r)++[negDir j]
  have lStop : stop y l = x := rail_connector_stop y x
  have rStop : stop y' r = x' := rail_connector_stop y' x'
  have cross : stop y (l++[posDir d]) = x' := by rw [stop_append,lStop]; rfl
  have back : stop y ((l++[posDir d])++reverse r) = y' := by
    rw [stop_append,cross,← rStop,reverse_stop]
  have closed : stop y P = y := by
    rw [show P = ((l++[posDir d])++reverse r)++[negDir j] by rfl,stop_append,back,yStep]
    change (y+step j)+(-step j) = y
    abel
  have lLen : l.length ≤ B := by
    have h : (l.length:ℤ) ≤ B := by rw [rail_connector_length,← first]; exact left
    exact_mod_cast h
  have rLen : r.length ≤ B := by
    have h : (r.length:ℤ) ≤ B := by rw [rail_connector_length,← second]; exact right
    exact_mod_cast h
  refine ⟨y,P,closed,?_,?_⟩
  · simp only [P,List.length_append,List.length_singleton,reverse,List.length_map,List.length_reverse]
    omega
  intro U
  let pref := travel U b (positiveWalk (w.take i))
  let A := travel U y l
  let B' := travel U y' r
  let V := U (y,j)
  have unfoldLeft : wilsonStripFrame U b w x = pref*A := rfl
  have unfoldRight : wilsonStripFrame U b w x' = (pref*V)*B' := by
    unfold wilsonStripFrame
    rw [nextLayer]
    change travel U b (positiveWalk (w.take (i+1)))*B' = _
    have next : w.take (i+1) = w.take i++[w.getD i 0] := by
      rw [List.take_add_one,List.getElem?_eq_getElem inside,List.getD,List.getElem?_eq_getElem inside]
      rfl
    have reach : stop b (positiveWalk (w.take i)) = y := by
      funext e
      exact positive_rail_stop b _ e
    rw [next,show positiveWalk (w.take i ++ [w.getD i 0]) =
        positiveWalk (w.take i) ++ [posDir j] from List.map_append,
      travel_append,reach]
    simp [pref,V,travel,Step.pos_read]
  have readD : travel U x [posDir d] = U (x,d) := by
    simp only [travel,Step.pos_read,mul_one]
  have readJ : travel U y' [negDir j] = V⁻¹ := by
    rw [yStep]
    simp [travel,Step.neg_read,V]
  have revRead : travel U x' (reverse r) = B'⁻¹ := by
    rw [← rStop,travel_reverse]
  have loop : travel U y P = A * U (x,d) * B'⁻¹ * V⁻¹ := by
    change travel U y (((l++[posDir d])++reverse r)++[negDir j]) = _
    rw [travel_append,back,readJ,travel_append,cross,revRead,travel_append,lStop,readD]
  have g : Lattice.gauge (wilsonStripFrame U b w) U (x,d) =
      pref * (travel U y P) * pref⁻¹ := by
    change (wilsonStripFrame U b w x)*U (x,d)*(wilsonStripFrame U b w x')⁻¹ = _
    rw [unfoldLeft,unfoldRight,loop]
    group
  rw [g,SUtwo.price_conj]

end

end Foundations.Substitutions.WilsonTick
