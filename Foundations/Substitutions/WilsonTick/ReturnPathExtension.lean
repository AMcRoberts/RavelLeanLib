import Mathlib.Algebra.Order.Chebyshev
import Foundations.Substitutions.WilsonTick.BlockCurv
import Foundations.Substitutions.WilsonTick.ReturnCarrierRigidity

/-! A new based return is extended by commuting neighbouring lattice
steps. Each exchange is paid by the actual plaquette transported along
the common prefix. The winding moves are kept as separate generators. -/

namespace Foundations.Substitutions.WilsonTick
open YM YM.Lattice YM.Wilson YM.Next.Foundations
open scoped Quaternion

variable {n : Side}

/-- Interpret an axis word by positively oriented Wilson links. -/
def positiveWalk (w : List Axis) : Walk := w.map posDir

/-- The relative holonomy of two readings of the same anchored word. -/
def relativeRead (U V : Config SUtwo n) (b : Site n) (w : List Axis) : SUtwo.El :=
  (travel U b (positiveWalk w))⁻¹ * travel V b (positiveWalk w)

/-- A square inserted after a common prefix and brought back to the
base. Its order is the exchange from the second path to the first. -/
def transportedReturnSquare (pref : List Axis) (i j : Axis) : Walk :=
  positiveWalk (pref ++ [i,j]) ++ reverse (positiveWalk (pref ++ [j,i]))

theorem positive_stop_count (b : Site n) (w : List Axis) (i : Axis) :
    stop b (positiveWalk w) i = b i + (w.count i : Per n) := by
  induction w generalizing b with
  | nil => simp [positiveWalk,stop]
  | cons a w ih =>
    change stop (b + (posDir a).vec) (positiveWalk w) i =
      b i + ((a :: w).count i : Per n)
    rw [Step.vec_pos,ih,Pi.add_apply,step_apply,List.count_cons]
    by_cases e : a = i
    · subst a
      simp only [if_true,beq_self_eq_true,Nat.cast_add,Nat.cast_one]
      abel
    · simp [e,Ne.symm e]

private theorem positive_swap_end (b : Site n) (pref : List Axis) (i j : Axis) :
    stop b (positiveWalk (pref ++ [i,j])) = stop b (positiveWalk (pref ++ [j,i])) := by
  unfold positiveWalk
  rw [List.map_append,List.map_append,stop_append,stop_append]
  simp only [List.map_cons,List.map_nil,stop,Step.vec_pos]
  abel

private theorem transportedReturnSquare_closed (b : Site n) (pref : List Axis) (i j : Axis) :
    stop b (transportedReturnSquare pref i j) = b := by
  unfold transportedReturnSquare
  rw [stop_append,positive_swap_end,reverse_stop]

private theorem transportedReturnSquare_read (U : Config SUtwo n) (b : Site n)
    (pref : List Axis) (i j : Axis) :
    travel U b (transportedReturnSquare pref i j) =
      travel U b (positiveWalk (pref ++ [i,j])) *
        (travel U b (positiveWalk (pref ++ [j,i])))⁻¹ := by
  unfold transportedReturnSquare
  rw [travel_append,positive_swap_end,travel_reverse]

private theorem relative_read_append (U V : Config SUtwo n) (b : Site n)
    (w q : List Axis) :
    relativeRead U V b (w++q) =
      (travel U (stop b (positiveWalk w)) (positiveWalk q))⁻¹ *
        relativeRead U V b w * travel V (stop b (positiveWalk w)) (positiveWalk q) := by
  unfold relativeRead
  rw [show positiveWalk (w++q) = positiveWalk w ++ positiveWalk q from List.map_append,
    travel_append,travel_append]
  group

/-- Reordering a return cannot create an independent distinction
when the actual transported plaquettes agree. The comparison
works with any unchanged prefix or suffix. -/
private theorem relative_read_of_permutation (U V : Config SUtwo n) (b : Site n)
    (squares : ∀ pref i j, travel U b (transportedReturnSquare pref i j) =
      travel V b (transportedReturnSquare pref i j))
    {u v : List Axis} (perm : u.Perm v) (pref : List Axis) :
    relativeRead U V b (pref ++ u) = relativeRead U V b (pref ++ v) := by
  induction perm generalizing pref with
  | nil => rfl
  | cons i _ ih =>
    simpa only [List.append_assoc,List.singleton_append] using ih (pref ++ [i])
  | swap i j tail =>
    have h := squares pref j i
    rw [transportedReturnSquare_read,transportedReturnSquare_read] at h
    have k : relativeRead U V b (pref ++ [j,i]) = relativeRead U V b (pref ++ [i,j]) := by
      unfold relativeRead
      have e := congrArg (fun x =>
        (travel U b (positiveWalk (pref ++ [j,i])))⁻¹ * x *
          travel V b (positiveWalk (pref ++ [i,j]))) h
      simpa only [mul_assoc,inv_mul_cancel,one_mul,mul_one,inv_mul_cancel_left] using e.symm
    rw [show pref ++ j :: i :: tail = (pref ++ [j,i]) ++ tail by simp,
      show pref ++ i :: j :: tail = (pref ++ [i,j]) ++ tail by simp,
      relative_read_append U V b (pref ++ [j,i]) tail,
      relative_read_append U V b (pref ++ [i,j]) tail,positive_swap_end,k]
  | trans _ _ ih₁ ih₂ => exact (ih₁ pref).trans (ih₂ pref)

/-- A shared continuation cannot amplify an elementary exchange.
The change of the relative return is exactly the chordal mismatch
of the transported plaquette, even with an arbitrary suffix. -/
theorem relative_return_exchange_cost (U V : Config SUtwo n) (b : Site n)
    (pref tail : List Axis) (i j : Axis) :
    ‖(Orient.lift (relativeRead U V b ((pref ++ [i,j]) ++ tail)) : ℍ[ℝ]) -
      (Orient.lift (relativeRead U V b ((pref ++ [j,i]) ++ tail)) : ℍ[ℝ])‖ =
      ‖(Orient.lift (travel V b (transportedReturnSquare pref i j)) : ℍ[ℝ]) -
        (Orient.lift (travel U b (transportedReturnSquare pref i j)) : ℍ[ℝ])‖ := by
  let a := pref ++ [i,j]
  let c := pref ++ [j,i]
  let P := (travel U b (positiveWalk a))⁻¹
  let Q := travel V b (positiveWalk c)
  let u := travel U b (transportedReturnSquare pref i j)
  let v := travel V b (transportedReturnSquare pref i j)
  have ea : relativeRead U V b a = P * v * Q := by
    unfold relativeRead P v Q a c
    rw [transportedReturnSquare_read]
    group
  have ec : relativeRead U V b c = P * u * Q := by
    unfold relativeRead P u Q a c
    rw [transportedReturnSquare_read]
    group
  change ‖(Orient.lift (relativeRead U V b (a ++ tail)) : ℍ[ℝ]) -
    (Orient.lift (relativeRead U V b (c ++ tail)) : ℍ[ℝ])‖ =
      ‖(Orient.lift v : ℍ[ℝ]) - (Orient.lift u : ℍ[ℝ])‖
  have ends : stop b (positiveWalk a) = stop b (positiveWalk c) :=
    positive_swap_end b pref i j
  rw [relative_read_append U V b a tail, relative_read_append U V b c tail, ends,ea,ec]
  simp only [Orient.lift_mul]
  repeat rw [← sub_mul]
  repeat rw [← mul_sub]
  simp only [norm_mul,Orient.lift_norm,one_mul,mul_one]
  rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Orient.lift_norm, Orient.lift_norm, one_mul, mul_one]

/-- The cost of an elementary transported exchange between two
already realized path histories. -/
noncomputable def returnSquareDiscrepancy (U V : Config SUtwo n) (b : Site n)
    (cell : List Axis × Axis × Axis) : ℝ :=
  ‖(Orient.lift (travel V b (transportedReturnSquare cell.1 cell.2.1 cell.2.2)) : ℍ[ℝ]) -
    (Orient.lift (travel U b (transportedReturnSquare cell.1 cell.2.1 cell.2.2)) : ℍ[ℝ])‖

/-- The anchored path geometry selects the plaquette receipts before
either field is compared. A whole path rearrangement costs at most
the sum of those actual transported discrepancies. -/
theorem relative_return_permutation_budget {u v : List Axis} (perm : u.Perm v)
    (pref : List Axis) :
    ∃ cells : List (List Axis × Axis × Axis), ∀ {n : Side} (U V : Config SUtwo n) (b : Site n),
      ‖(Orient.lift (relativeRead U V b (pref ++ u)) : ℍ[ℝ]) -
        (Orient.lift (relativeRead U V b (pref ++ v)) : ℍ[ℝ])‖ ≤
          (cells.map (returnSquareDiscrepancy U V b)).sum := by
  induction perm generalizing pref with
  | nil =>
    exact ⟨[],fun U V b => by simp⟩
  | cons i _ ih =>
    obtain ⟨cells,h⟩ := ih (pref ++ [i])
    exact ⟨cells,fun U V b => by
      simpa only [List.append_assoc,List.singleton_append] using h U V b⟩
  | swap i j tail =>
    refine ⟨[(pref,j,i)],fun U V b => ?_⟩
    rw [show pref ++ j :: i :: tail = (pref ++ [j,i]) ++ tail by simp,
      show pref ++ i :: j :: tail = (pref ++ [i,j]) ++ tail by simp,
      relative_return_exchange_cost]
    simp [returnSquareDiscrepancy]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨c₁,h₁⟩ := ih₁ pref
    obtain ⟨c₂,h₂⟩ := ih₂ pref
    refine ⟨c₁++c₂,fun U V b => ?_⟩
    rw [List.map_append,List.sum_append]
    have tri (x y z : ℍ[ℝ]) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    exact (tri _ _ _).trans (add_le_add (h₁ U V b) (h₂ U V b))

open scoped Quaternion in
private theorem return_move_one_axis (i j : Axis) (count : ℕ) (pref tail : List Axis) :
    ∃ cells : List (List Axis × Axis × Axis), cells.length = count ∧
      ∀ {n : Side} (U V : Config SUtwo n) (b : Site n),
      ‖(Orient.lift (relativeRead U V b (pref ++ List.replicate count i ++ [j] ++ tail)) : ℍ[ℝ]) -
       (Orient.lift (relativeRead U V b (pref ++ [j] ++ List.replicate count i ++ tail)) : ℍ[ℝ])‖ ≤
        (cells.map (returnSquareDiscrepancy U V b)).sum := by
  induction count generalizing pref with
  | zero => exact ⟨[],rfl,fun U V b => by simp⟩
  | succ count ih =>
    obtain ⟨cells,len,h⟩ := ih (pref++[i])
    refine ⟨cells++[(pref,i,j)],by simp [len],?_⟩
    intro n U V b
    let first := pref ++ List.replicate (count+1) i ++ [j] ++ tail
    let middle := (pref ++ [i,j]) ++ (List.replicate count i ++ tail)
    let last := pref ++ [j] ++ List.replicate (count+1) i ++ tail
    have p : ‖(Orient.lift (relativeRead U V b first) : ℍ[ℝ]) -
        (Orient.lift (relativeRead U V b middle) : ℍ[ℝ])‖ ≤
      (cells.map (returnSquareDiscrepancy U V b)).sum := by
      simpa only [first,middle,List.replicate_succ,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using h U V b
    have q : ‖(Orient.lift (relativeRead U V b middle) : ℍ[ℝ]) -
        (Orient.lift (relativeRead U V b last) : ℍ[ℝ])‖ =
      returnSquareDiscrepancy U V b (pref,i,j) := by
      simpa only [middle,last,List.replicate_succ,List.append_assoc,List.singleton_append,
        List.cons_append,List.nil_append,returnSquareDiscrepancy] using
        relative_return_exchange_cost U V b pref (List.replicate count i ++ tail) i j
    have tri (x y z : ℍ[ℝ]) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    rw [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (tri _ _ _).trans (add_le_add p q.le)

open scoped Quaternion in
/-- Swapping two straight parent edges of lengths `p` and `q`
is precisely a rectangle of `p*q` fine plaquette exchanges. Their
order and transport prefixes are chosen independently of the fields. -/
theorem rectangle_return_exchange_budget (i j : Axis) (p q : ℕ) (pref tail : List Axis) :
    ∃ cells : List (List Axis × Axis × Axis), cells.length = p*q ∧
      ∀ {n : Side} (U V : Config SUtwo n) (b : Site n),
      ‖(Orient.lift (relativeRead U V b (pref ++ List.replicate p i ++
          List.replicate q j ++ tail)) : ℍ[ℝ]) -
       (Orient.lift (relativeRead U V b (pref ++ List.replicate q j ++
          List.replicate p i ++ tail)) : ℍ[ℝ])‖ ≤
        (cells.map (returnSquareDiscrepancy U V b)).sum := by
  induction q generalizing pref with
  | zero => exact ⟨[],rfl,fun U V b => by simp⟩
  | succ q ih =>
    obtain ⟨c₁,l₁,h₁⟩ := return_move_one_axis i j p pref (List.replicate q j ++ tail)
    obtain ⟨c₂,l₂,h₂⟩ := ih (pref++[j])
    refine ⟨c₁++c₂,by rw [List.length_append,l₁,l₂,Nat.mul_succ,add_comm],?_⟩
    intro n U V b
    let first := pref ++ List.replicate p i ++ List.replicate (q+1) j ++ tail
    let middle := pref ++ [j] ++ List.replicate p i ++ List.replicate q j ++ tail
    let last := pref ++ List.replicate (q+1) j ++ List.replicate p i ++ tail
    have u : ‖(Orient.lift (relativeRead U V b first) : ℍ[ℝ]) -
        (Orient.lift (relativeRead U V b middle) : ℍ[ℝ])‖ ≤
      (c₁.map (returnSquareDiscrepancy U V b)).sum := by
      simpa only [first,middle,List.replicate_succ,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using h₁ U V b
    have v : ‖(Orient.lift (relativeRead U V b middle) : ℍ[ℝ]) -
        (Orient.lift (relativeRead U V b last) : ℍ[ℝ])‖ ≤
      (c₂.map (returnSquareDiscrepancy U V b)).sum := by
      simpa only [middle,last,List.replicate_succ,List.append_assoc,
        List.singleton_append,List.cons_append,List.nil_append] using h₂ U V b
    rw [List.map_append,List.sum_append]
    have tri (x y z : ℍ[ℝ]) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
      simpa only [dist_eq_norm] using dist_triangle x y z
    exact (tri _ _ _).trans (add_le_add u v)

private def coordinateWord (c : Axis → ℕ) : List Axis :=
  List.replicate (c 0) 0 ++ List.replicate (c 1) 1 ++
    List.replicate (c 2) 2 ++ List.replicate (c 3) 3

private theorem count_coordinateWord (c : Axis → ℕ) (i : Axis) :
    (coordinateWord c).count i = c i := by
  fin_cases i <;> simp [coordinateWord,List.count_append,List.count_replicate]

private def returnWord (b x : Site n) : List Axis :=
  coordinateWord fun i => (x i-b i).val

private theorem returnWord_end (b x : Site n) : stop b (positiveWalk (returnWord b x)) = x := by
  funext i
  rw [positive_stop_count,returnWord,count_coordinateWord,ZMod.natCast_zmod_val]
  abel

private theorem one_axis_winding_closed (b : Site n) (i : Axis) :
    stop b (positiveWalk (List.replicate n.val i)) = b := by
  funext j
  rw [positive_stop_count,List.count_replicate]
  by_cases h : i = j
  · simp [h]
  · simp [h]

private theorem periodic_next_coordinate (x : Per n) :
    (x+1).val = (x.val+1) % n.val := by
  calc
    (x+1).val = (((x.val+1 : ℕ) : Per n)).val := by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    _ = _ := ZMod.val_natCast _ _

private theorem returnWord_extend_perm (b x : Site n) (i : Axis) :
    (returnWord b x ++ [i]).Perm
      ((if (x i-b i).val + 1 < n.val then [] else List.replicate n.val i) ++
        returnWord b (x+step i)) := by
  classical
  apply List.perm_iff_count.mpr
  intro j
  simp only [returnWord,List.count_append,count_coordinateWord]
  by_cases eq : j = i
  · subst j
    have next : ((x + step i : Site n) i - b i).val = ((x i - b i).val + 1) % n.val := by
      simp only [Pi.add_apply,step_apply,eq_self,if_true]
      rw [show x i+1-b i = x i-b i+1 by abel,periodic_next_coordinate]
    rw [next]
    by_cases wrap : (x i-b i).val + 1 < n.val
    · simp [wrap,Nat.mod_eq_of_lt wrap]
    · have ht : (x i-b i).val + 1 = n.val := by
        have h : (x i-b i).val < n.val := ZMod.val_lt _
        omega
      simp [ht]
  · have next : ((x+step i : Site n) j - b j).val = (x j-b j).val := by
      simp [Pi.add_apply,step_apply,eq]
    rw [next]
    by_cases wrap : (x i-b i).val + 1 < n.val <;>
      simp [wrap,List.count_replicate,Ne.symm eq]

private theorem relative_read_after_winding (U V : Config SUtwo n) (b : Site n) (i : Axis)
    (same : travel U b (positiveWalk (List.replicate n.val i)) =
      travel V b (positiveWalk (List.replicate n.val i))) (w : List Axis) :
    relativeRead U V b (List.replicate n.val i ++ w) = relativeRead U V b w := by
  unfold relativeRead
  rw [show positiveWalk (List.replicate n.val i ++ w) =
    positiveWalk (List.replicate n.val i) ++ positiveWalk w from List.map_append]
  rw [travel_append,travel_append,one_axis_winding_closed,same]
  group

/-- The transported exchange loop is the real elementary plaquette
conjugated by its incoming prefix. -/
theorem transported_return_square_eq (U : Config SUtwo n) (b : Site n)
    (pref : List Axis) (i j : Axis) :
    travel U b (transportedReturnSquare pref i j) =
      travel U b (positiveWalk pref) *
        travel U (stop b (positiveWalk pref)) (square i j) *
        (travel U b (positiveWalk pref))⁻¹ := by
  have eq : transportedReturnSquare pref i j =
      positiveWalk pref ++ square i j ++ reverse (positiveWalk pref) := by
    simp [transportedReturnSquare,positiveWalk,reverse,square,List.reverse_append,List.append_assoc]
  rw [eq,travel_append,stop_append,square_stop,travel_append,travel_reverse]

/-- Exact exhaustion of the ways to extend an anchored Wilson path.
Adjacent swaps account for the transported local plaquettes; a wrap
accounts for one of the four winding returns. If these realised
relations agree, extending a path by any edge cannot give a new
relative return. -/
theorem gauge_of_transported_squares_and_windings (U V : Config SUtwo n) (b : Site n)
    (squares : ∀ pref i j, travel U b (transportedReturnSquare pref i j) =
      travel V b (transportedReturnSquare pref i j))
    (winding : ∀ i : Axis, travel U b (List.replicate n.val (posDir i)) =
      travel V b (List.replicate n.val (posDir i))) :
    ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  let t := fun x => (relativeRead U V b (returnWord b x))⁻¹
  refine ⟨t,funext fun e => ?_⟩
  rcases e with ⟨x,i⟩
  have tail :
      relativeRead U V b (returnWord b x ++ [i]) =
        relativeRead U V b (returnWord b (x+step i)) := by
    have perm := relative_read_of_permutation U V b squares (returnWord_extend_perm b x i) []
    simp only [List.nil_append] at perm
    rw [perm]
    by_cases hx : (x i-b i).val + 1 < n.val
    · simp [hx]
    · rw [if_neg hx,relative_read_after_winding]
      simpa only [positiveWalk,List.map_replicate] using winding i
  have extend :
      relativeRead U V b (returnWord b x ++ [i]) =
        (U (x,i))⁻¹ * relativeRead U V b (returnWord b x) * V (x,i) := by
    unfold relativeRead
    rw [show positiveWalk (returnWord b x ++ [i]) =
      positiveWalk (returnWord b x) ++ [posDir i] from by simp [positiveWalk],
      travel_append,travel_append,returnWord_end]
    simp [travel,mul_assoc]
  rw [extend] at tail
  change t x * U (x,i) * (t (x+step i))⁻¹ = V (x,i)
  unfold t
  rw [← tail]
  group

/-- With one constant frame at the base fixed, the four winding
holonomies and the based elementary plaquette relations exhaust the
remaining comparison. A compatible extension introduces no extra
closed-return holonomy. -/
theorem gauge_of_aligned_transported_squares_and_windings (U V : Config SUtwo n)
    (b : Site n) (g : SUtwo.El)
    (squares : ∀ pref i j, g * travel U b (transportedReturnSquare pref i j) * g⁻¹ =
      travel V b (transportedReturnSquare pref i j))
    (winding : ∀ i : Axis, g * travel U b (List.replicate n.val (posDir i)) * g⁻¹ =
      travel V b (List.replicate n.val (posDir i))) :
    ∃ t : Site n → SUtwo.El, Lattice.gauge t U = V := by
  let F := Lattice.gauge (fun _ => g) U
  have sq (pref : List Axis) (i j : Axis) :
      travel F b (transportedReturnSquare pref i j) =
        travel V b (transportedReturnSquare pref i j) := by
    unfold F
    rw [travel_gauge]
    exact squares pref i j
  have wind (i : Axis) :
      travel F b (List.replicate n.val (posDir i)) =
        travel V b (List.replicate n.val (posDir i)) := by
    unfold F
    rw [travel_gauge]
    exact winding i
  obtain ⟨t,h⟩ := gauge_of_transported_squares_and_windings F V b sq wind
  refine ⟨fun x => t x * g, ?_⟩
  rw [← h]
  funext e
  unfold F Lattice.gauge
  group

/-- The complete anchored return data are the transported curvature
relations and the primitive winding returns, compared in one frame.
There is no further independent extension of the based path law. -/
theorem gauge_iff_aligned_transported_squares_and_windings (U V : Config SUtwo n)
    (b : Site n) :
    (∃ t : Site n → SUtwo.El, Lattice.gauge t U = V) ↔
    ∃ g : SUtwo.El,
      (∀ pref i j, g * travel U b (transportedReturnSquare pref i j) * g⁻¹ =
        travel V b (transportedReturnSquare pref i j)) ∧
      ∀ i : Axis, g * travel U b (List.replicate n.val (posDir i)) * g⁻¹ =
        travel V b (List.replicate n.val (posDir i)) := by
  constructor
  · rintro ⟨t,ht⟩
    refine ⟨t b,?_,?_⟩
    · intro pref i j
      rw [← ht, travel_gauge, transportedReturnSquare_closed]
    · intro i
      rw [← ht, travel_gauge]
      have e := one_axis_winding_closed b i
      simp only [positiveWalk,List.map_replicate] at e
      rw [e]
  · rintro ⟨g,sq,wind⟩
    exact gauge_of_aligned_transported_squares_and_windings U V b g sq wind

/-- On a flat collar occupying the whole torus, the remaining
extension data are exactly the winding returns. -/
theorem flat_gauge_iff_aligned_windings (U V : Config SUtwo n) (b : Site n)
    (flatU : ∀ x i j, travel U x (square i j) = 1)
    (flatV : ∀ x i j, travel V x (square i j) = 1) :
    (∃ t : Site n → SUtwo.El, Lattice.gauge t U = V) ↔
    ∃ g : SUtwo.El, ∀ i : Axis,
      g * travel U b (List.replicate n.val (posDir i)) * g⁻¹ =
        travel V b (List.replicate n.val (posDir i)) := by
  rw [gauge_iff_aligned_transported_squares_and_windings U V b]
  constructor
  · rintro ⟨g,_,w⟩
    exact ⟨g,w⟩
  · rintro ⟨g,w⟩
    refine ⟨g,?_,w⟩
    intro pref i j
    simp_rw [transported_return_square_eq,flatU,flatV,mul_one,mul_inv_cancel]
    group

noncomputable def returnChord (x y : SUtwo.El) : ℝ :=
  ‖(Orient.lift x : ℍ[ℝ]) - (Orient.lift y : ℍ[ℝ])‖

theorem returnChord_left (u x y : SUtwo.El) :
    returnChord (u*x) (u*y) = returnChord x y := by
  unfold returnChord
  simp only [Orient.lift_mul, ← mul_sub, norm_mul, Orient.lift_norm, one_mul]

theorem returnChord_right (u x y : SUtwo.El) :
    returnChord (x*u) (y*u) = returnChord x y := by
  unfold returnChord
  simp only [Orient.lift_mul, ← sub_mul, norm_mul, Orient.lift_norm, mul_one]

theorem returnChord_symm (x y : SUtwo.El) :
    returnChord x y = returnChord y x := norm_sub_rev _ _

theorem returnChord_triangle (x y z : SUtwo.El) :
    returnChord x z ≤ returnChord x y + returnChord y z := by
  unfold returnChord
  simpa only [dist_eq_norm] using dist_triangle
    (Orient.lift x : ℍ[ℝ]) (Orient.lift y : ℍ[ℝ]) (Orient.lift z : ℍ[ℝ])

private theorem relative_read_winding_cost (U V : Config SUtwo n) (b : Site n)
    (i : Axis) (w : List Axis) :
    returnChord (relativeRead U V b (List.replicate n.val i ++ w)) (relativeRead U V b w) =
      returnChord (travel U b (List.replicate n.val (posDir i)))
        (travel V b (List.replicate n.val (posDir i))) := by
  let L := List.replicate n.val i
  let P := (travel U b (positiveWalk w))⁻¹
  let Q := travel V b (positiveWalk w)
  let X := travel U b (positiveWalk L)
  let Y := travel V b (positiveWalk L)
  have e : positiveWalk L = List.replicate n.val (posDir i) := by simp [positiveWalk,L]
  rw [← e]
  change returnChord (relativeRead U V b (L ++ w)) (relativeRead U V b w) = returnChord X Y
  rw [relative_read_append U V b L w, one_axis_winding_closed b i]
  change returnChord (P * (X⁻¹*Y) * Q) (P*Q) = _
  rw [show P*Q = P*1*Q by rw [mul_one], returnChord_right,returnChord_left]
  calc
    _ = returnChord (X*(X⁻¹*Y)) (X*1) := (returnChord_left X _ _).symm
    _ = _ := by simp [returnChord_symm X Y]


/-- The return comparisons used to extend the reference path by one
link: the exchanged squares, and its winding charge if it wraps. -/
noncomputable def returnLinkBudget (b : Site n) (cells : Edge (Site n) → List (List Axis × Axis × Axis))
    (U V : Config SUtwo n) (e : Edge (Site n)) : ℝ :=
  (List.map (returnSquareDiscrepancy U V b) (cells e)).sum +
    if (e.1 e.2-b e.2).val + 1 < n.val then 0
    else ‖(Orient.lift (travel U b (List.replicate n.val (posDir e.2))) : ℍ[ℝ]) -
      (Orient.lift (travel V b (List.replicate n.val (posDir e.2))) : ℍ[ℝ])‖


/-- The receipt list is fixed before the fields are read. Its price
is continuous in the two native fields, including at wrapped edges. -/
theorem return_link_budget_continuous (b : Site n)
    (cells : Edge (Site n) → List (List Axis × Axis × Axis)) (e : Edge (Site n)) :
    Continuous (fun p : Config SUtwo n × Config SUtwo n => returnLinkBudget b cells p.1 p.2 e) := by
  let Y := Config SUtwo n × Config SUtwo n
  have chord (w : Walk) (x y : Y → Config SUtwo n) (xc : Continuous x) (yc : Continuous y) :
      Continuous (fun p => ‖(Orient.lift (travel (x p) b w) : ℍ[ℝ]) -
        (Orient.lift (travel (y p) b w) : ℍ[ℝ])‖) := by
    have liftC : Continuous (fun u : SUtwo.El => (Orient.lift u : ℍ[ℝ])) :=
      continuous_subtype_val.comp Orient.lift_cont
    have readC := liftC.comp (continuous_travel (G := SUtwo) w b)
    exact ((readC.comp xc).sub (readC.comp yc)).norm
  have price (f : List Axis × Axis × Axis) :
      Continuous (fun p : Y => returnSquareDiscrepancy p.1 p.2 b f) :=
    chord _ _ _ continuous_snd continuous_fst
  have list (f : List (List Axis × Axis × Axis)) :
      Continuous (fun p : Y => (f.map (returnSquareDiscrepancy p.1 p.2 b)).sum) := by
    induction f with
    | nil => exact continuous_const
    | cons x xs ih => exact (price x).add ih
  unfold returnLinkBudget
  split_ifs with h
  · simpa only [add_zero] using list (cells e)
  · exact (list (cells e)).add (chord _ _ _ continuous_fst continuous_snd)

private noncomputable def permutationReceipts (u v : List Axis) : List (List Axis × Axis × Axis) :=
  open Classical in
  if h : u.Perm v then Classical.choose (relative_return_permutation_budget h []) else []

private theorem permutation_receipts_bound {u v : List Axis} (h : u.Perm v)
    (U V : Config SUtwo n) (b : Site n) :
    returnChord (relativeRead U V b u) (relativeRead U V b v) ≤
      ((permutationReceipts u v).map (returnSquareDiscrepancy U V b)).sum := by
  classical
  rw [permutationReceipts, dif_pos h]
  simpa only [returnChord, List.nil_append] using
    (Classical.choose_spec (relative_return_permutation_budget h [])) U V b

private def boundedReturnWords (D : ℕ) : Finset (List Axis) :=
  open Classical in
  (Finset.range (D+1)).biUnion fun k =>
    (Finset.univ : Finset (Fin k → Axis)).image List.ofFn

private theorem mem_bounded_return_words (w : List Axis) {D : ℕ} (h : w.length ≤ D) :
    w ∈ boundedReturnWords D := by
  classical
  exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega),
    Finset.mem_image.mpr ⟨fun k : Fin w.length => w[k], Finset.mem_univ _, List.ofFn_getElem⟩⟩

/-- The number of filling plaquettes needed for a path of bounded
length is bounded before the torus or the two fields are specified. -/
noncomputable def returnReceiptCap (D : ℕ) : ℕ :=
  ((boundedReturnWords D) ×ˢ (boundedReturnWords D)).sup
    (fun uv => (permutationReceipts uv.1 uv.2).length)

theorem return_receipt_cap_mono : Monotone returnReceiptCap := by
  classical
  intro D E h
  have sub : boundedReturnWords D ⊆ boundedReturnWords E := by
    intro w hw
    obtain ⟨k, hk, hw⟩ := Finset.mem_biUnion.mp hw
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (by
      have hD := Finset.mem_range.mp hk
      omega), hw⟩
  exact Finset.sup_mono (Finset.product_subset_product sub sub)

private theorem permutation_receipts_card_le {u v : List Axis} (h : u.Perm v) :
    (permutationReceipts u v).length ≤ returnReceiptCap u.length := by
  exact Finset.le_sup (f := fun uv => (permutationReceipts uv.1 uv.2).length)
    (b := (u,v)) (Finset.mem_product.mpr ⟨mem_bounded_return_words u le_rfl,
      mem_bounded_return_words v h.length_eq.ge⟩)

/-- Length of the ordered coordinate path in the chart based at b. -/
def returnChartLength (b x : Site n) : ℕ :=
  (x 0-b 0).val + (x 1-b 1).val + (x 2-b 2).val + (x 3-b 3).val

private theorem return_word_length (b x : Site n) :
    (returnWord b x).length = returnChartLength b x := by
  simp [returnWord, returnChartLength, coordinateWord, Nat.add_assoc]

private def positiveWalkLinks : Site n → List Axis → List (Edge (Site n))
  | _, [] => []
  | x, d::w => (x,d) :: positiveWalkLinks (x + step d) w

/-- Actual ordered fine links used by the based return from b to x. -/
def orderedReturnLinks (b x : Site n) : List (Edge (Site n)) :=
  positiveWalkLinks b (returnWord b x)

private theorem travel_positive_congr_links {U V : Config SUtwo n} (b : Site n) (w : List Axis)
    (agree : ∀ e ∈ positiveWalkLinks b w, U e = V e) :
    travel U b (positiveWalk w) = travel V b (positiveWalk w) := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih =>
    have head := agree (b,d) (List.mem_cons_self ..)
    have rest := ih (b + step d) (fun e he => agree e (List.mem_cons_of_mem _ he))
    change (posDir d).read U b * travel U (b + (posDir d).vec) (positiveWalk w) =
      (posDir d).read V b * travel V (b + (posDir d).vec) (positiveWalk w)
    have read_eq : (posDir d).read U b = (posDir d).read V b := head
    rw [Step.vec_pos,rest,read_eq]

/-- Compare the two actual ordered transports from the common base.
The gauge is a function of the source records, so it can be chosen
before drawing any of the descendant coordinates. -/
def orderedReturnFrame (b : Site n) (U V : Config SUtwo n) (x : Site n) : SUtwo.El :=
  (relativeRead U V b (returnWord b x))⁻¹

theorem ordered_return_frame_congr_links (b x : Site n) (U V U' V' : Config SUtwo n)
    (plus : ∀ e ∈ orderedReturnLinks b x, U e = U' e)
    (minus : ∀ e ∈ orderedReturnLinks b x, V e = V' e) :
    orderedReturnFrame b U V x = orderedReturnFrame b U' V' x := by
  unfold orderedReturnFrame relativeRead
  rw [travel_positive_congr_links b (returnWord b x) plus,
    travel_positive_congr_links b (returnWord b x) minus]

theorem ordered_return_frame_continuous (b : Site n) :
    Continuous (fun p : Config SUtwo n × Config SUtwo n => orderedReturnFrame b p.1 p.2) := by
  apply continuous_pi
  intro x
  let w := positiveWalk (returnWord b x)
  have h := continuous_travel (G := SUtwo) w b
  exact (((h.comp continuous_fst).inv.mul (h.comp continuous_snd))).inv

/-- A single gauge compares all extended links. For each link the
reference geometry supplies an explicit list of exchanged plaquettes.
Only a wrapped link pays an additional primitive winding discrepancy. -/
theorem gauge_extension_ordered_frame_budget (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ U V : Config SUtwo n, ∀ e : Edge (Site n),
      ‖(Orient.lift (Lattice.gauge (orderedReturnFrame b U V) U e) : ℍ[ℝ]) -
        (Orient.lift (V e) : ℍ[ℝ])‖ ≤
        returnLinkBudget b cells U V e := by
  classical
  let path (e : Edge (Site n)) :=
    (if (e.1 e.2-b e.2).val+1 < n.val then [] else List.replicate n.val e.2) ++
      returnWord b (e.1+step e.2)
  let cells := fun e : Edge (Site n) => permutationReceipts (returnWord b e.1 ++ [e.2]) (path e)
  refine ⟨cells, ?_, fun U V => ?_⟩
  · intro e
    simpa only [cells, List.length_append, List.length_singleton, return_word_length] using
      permutation_receipts_card_le (returnWord_extend_perm b e.1 e.2)
  let t := orderedReturnFrame b U V
  intro e
  let w := returnWord b e.1 ++ [e.2]
  let z := returnWord b (e.1+step e.2)
  have first : returnChord (relativeRead U V b w) (relativeRead U V b (path e)) ≤
      (List.map (returnSquareDiscrepancy U V b) (cells e)).sum := by
    exact permutation_receipts_bound (returnWord_extend_perm b e.1 e.2) U V b
  have second : returnChord (relativeRead U V b (path e)) (relativeRead U V b z) =
      if (e.1 e.2-b e.2).val + 1 < n.val then 0 else
        returnChord (travel U b (List.replicate n.val (posDir e.2)))
          (travel V b (List.replicate n.val (posDir e.2))) := by
    by_cases e0 : (e.1 e.2-b e.2).val+1 < n.val
    · simp [path,z,e0,returnChord]
    · simp only [path,z,if_neg e0,relative_read_winding_cost]
  have chart : relativeRead U V b w =
      (U e)⁻¹ * relativeRead U V b (returnWord b e.1) * V e := by
    unfold w relativeRead
    rw [show positiveWalk (returnWord b e.1 ++ [e.2]) =
      positiveWalk (returnWord b e.1) ++ [posDir e.2] from by simp [positiveWalk],
      travel_append,travel_append,returnWord_end]
    simp [travel,mul_assoc]
  have c : returnChord (Lattice.gauge t U e) (V e) =
      returnChord (relativeRead U V b w) (relativeRead U V b z) := by
    rw [← returnChord_left (t e.1 * U e) (relativeRead U V b w),
      returnChord_symm (Lattice.gauge t U e) (V e)]
    have hV : t e.1 * U e * relativeRead U V b w = V e := by
      rw [chart]
      unfold t orderedReturnFrame
      group
    have hU : t e.1 * U e * relativeRead U V b z = Lattice.gauge t U e := by
      unfold z t orderedReturnFrame Lattice.gauge
      rw [inv_inv]
    rw [hV,hU]
  change returnChord (Lattice.gauge t U e) (V e) ≤ _
  rw [c]
  exact (returnChord_triangle _ _ _).trans (add_le_add first second.le)


/-- A single gauge compares all extended links. For each link the
reference geometry supplies an explicit list of exchanged plaquettes.
Only a wrapped link pays an additional primitive winding discrepancy. -/
theorem gauge_extension_budget_bounded (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ U V : Config SUtwo n, ∃ t : Site n → SUtwo.El, ∀ e : Edge (Site n),
      ‖(Orient.lift (Lattice.gauge t U e) : ℍ[ℝ]) - (Orient.lift (V e) : ℍ[ℝ])‖ ≤
        returnLinkBudget b cells U V e := by
  obtain ⟨cells,count,compare⟩ := gauge_extension_ordered_frame_budget b
  exact ⟨cells,count,fun U V => ⟨orderedReturnFrame b U V,compare U V⟩⟩


theorem returnChord_inv (x y : SUtwo.El) :
    returnChord x⁻¹ y⁻¹ = returnChord x y := by
  calc
    _ = returnChord (x*x⁻¹) (x*y⁻¹) := (returnChord_left x _ _).symm
    _ = returnChord ((x*x⁻¹)*y) ((x*y⁻¹)*y) := (returnChord_right y _ _).symm
    _ = _ := by simp [mul_assoc,returnChord_symm]

/-- The near return frame extends to the far cut with one explicitly
identified additional charge. It compares the two relative transports
at the endpoints of the same edge. -/
theorem ordered_return_synchronizes_cut (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ (X W Y Z : Config SUtwo n) (e : Edge (Site n)),
      let u := orderedReturnFrame b X W
      let v := orderedReturnFrame b Y Z
      let x := e.1
      let y := x + step e.2
      ‖(Orient.lift (Lattice.gauge u Y e) : ℍ[ℝ]) - (Orient.lift (Z e) : ℍ[ℝ])‖ ≤
        returnLinkBudget b cells Y Z e +
          ‖(Orient.lift (u x) : ℍ[ℝ]) - (Orient.lift (v x) : ℍ[ℝ])‖ +
          ‖(Orient.lift (u y) : ℍ[ℝ]) - (Orient.lift (v y) : ℍ[ℝ])‖ := by
  obtain ⟨cells, count, compare⟩ := gauge_extension_ordered_frame_budget b
  refine ⟨cells,count,fun X W Y Z e => ?_⟩
  intro u v x y
  let M := v x * Y e * (u y)⁻¹
  have first : returnChord (Lattice.gauge u Y e) M = returnChord (u x) (v x) := by
    unfold M Lattice.gauge
    change returnChord (u x * Y e * (u y)⁻¹) (v x * Y e * (u y)⁻¹) = _
    rw [returnChord_right,returnChord_right]
  have second : returnChord M (Lattice.gauge v Y e) = returnChord (u y) (v y) := by
    unfold M Lattice.gauge
    change returnChord (v x * Y e * (u y)⁻¹) (v x * Y e * (v y)⁻¹) = _
    rw [returnChord_left,returnChord_inv]
  have third : returnChord (Lattice.gauge v Y e) (Z e) ≤ returnLinkBudget b cells Y Z e :=
    compare Y Z e
  change returnChord (Lattice.gauge u Y e) (Z e) ≤
    returnLinkBudget b cells Y Z e + returnChord (u x) (v x) + returnChord (u y) (v y)
  have tri := (returnChord_triangle (Lattice.gauge u Y e) (Lattice.gauge v Y e) (Z e)).trans
    (add_le_add (returnChord_triangle (Lattice.gauge u Y e) M (Lattice.gauge v Y e)) third)
  rw [first,second] at tri
  linarith only [tri]

/-- A single common frame estimates every extended link. -/
theorem gauge_extension_budget (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      ∀ U V : Config SUtwo n, ∃ t : Site n → SUtwo.El, ∀ e : Edge (Site n),
      ‖(Orient.lift (Lattice.gauge t U e) : ℍ[ℝ]) - (Orient.lift (V e) : ℍ[ℝ])‖ ≤
        returnLinkBudget b cells U V e := by
  obtain ⟨cells, _, h⟩ := gauge_extension_budget_bounded b
  exact ⟨cells, h⟩

/-- A transported return square pays for its full two-field
discrepancy using only the two actual plaquette prices. -/
theorem return_square_discrepancy_sq_le_plaquette_prices
    (U V : Config SUtwo n) (b : Site n) (cell : List Axis × Axis × Axis) :
    returnSquareDiscrepancy U V b cell ^ 2 ≤
      4 * (SUtwo.price (travel U (stop b (positiveWalk cell.1)) (square cell.2.1 cell.2.2)) +
           SUtwo.price (travel V (stop b (positiveWalk cell.1)) (square cell.2.1 cell.2.2))) := by
  let r := transportedReturnSquare cell.1 cell.2.1 cell.2.2
  let u := travel U b r
  let v := travel V b r
  have energy (z : SUtwo.El) :
      ‖(Orient.lift z : ℍ[ℝ])-1‖^2 = 2*SUtwo.price z := by
    have h := Bridge.price_Φ (Orient.lift z)
    rw [Orient.Φ_lift] at h
    rw [norm_sub_sq_real, Orient.lift_norm, norm_one, Quaternion.inner_def, star_one, mul_one, h]
    ring
  let x : ℍ[ℝ] := Orient.lift u
  let y : ℍ[ℝ] := Orient.lift v
  have tri : ‖y-x‖ ≤ ‖y-1‖ + ‖x-1‖ := by
    calc
      _ = ‖(y-1)+(1-x)‖ := by congr 1; abel
      _ ≤ _ := by simpa only [norm_sub_rev (1 : ℍ[ℝ]) x] using norm_add_le (y-1) (1-x)
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  have bound : ‖y-x‖^2 ≤ 4 * (SUtwo.price u + SUtwo.price v) := by
    have A : ‖x-1‖^2 = 2*SUtwo.price u := energy u
    have B : ‖y-1‖^2 = 2*SUtwo.price v := energy v
    nlinarith only [sq, A, B, sq_nonneg (‖x-1‖-‖y-1‖)]
  change ‖y-x‖^2 ≤ _
  refine bound.trans_eq ?_
  dsimp [u, v, r]
  rw [transported_return_square_eq U, transported_return_square_eq V,
    SUtwo.price_conj, SUtwo.price_conj]

/-- On nonwrapping links, one common frame reduces the squared link
discrepancy to the curvature of the actual path filling. The list of
plaquettes is selected geometrically, before reading either field. -/
theorem gauge_extension_ordered_thermal_plaquette_budget (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ U V : Config SUtwo n, ∀ e : Edge (Site n), (e.1 e.2-b e.2).val + 1 < n.val →
          ‖(Orient.lift (Lattice.gauge (orderedReturnFrame b U V) U e) : ℍ[ℝ]) - Orient.lift (V e)‖^2 ≤
            4 * ((cells e).length : ℝ) * ∑ k : Fin (cells e).length,
              let cell := (cells e)[k]
              let x := stop b (positiveWalk cell.1)
              SUtwo.price (travel U x (square cell.2.1 cell.2.2)) +
                SUtwo.price (travel V x (square cell.2.1 cell.2.2)) := by
  obtain ⟨cells, count, compare⟩ := gauge_extension_ordered_frame_budget b
  refine ⟨cells,count,fun U V e noWrap => ?_⟩
  have he := compare U V e
  simp only [returnLinkBudget, if_pos noWrap, add_zero] at he
  let d (k : Fin (cells e).length) := returnSquareDiscrepancy U V b (cells e)[k]
  have listEq : ((cells e).map (returnSquareDiscrepancy U V b)).sum = ∑ k, d k := by
    calc
      _ = ((List.ofFn (fun k : Fin (cells e).length => (cells e)[k])).map
          (returnSquareDiscrepancy U V b)).sum :=
        congrArg (fun l => (l.map (returnSquareDiscrepancy U V b)).sum) List.ofFn_getElem.symm
      _ = (List.ofFn d).sum := by rw [List.map_ofFn]; rfl
      _ = _ := List.sum_ofFn
  rw [listEq] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  have cost := Finset.sum_le_sum (s := Finset.univ)
    (fun (k : Fin (cells e).length) _ => return_square_discrepancy_sq_le_plaquette_prices U V b (cells e)[k])
  simp_rw [← Finset.mul_sum] at cost
  exact (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)).trans_eq (by ring)


/-- On nonwrapping links, one common frame reduces the squared link
discrepancy to the curvature of the actual path filling. The list of
plaquettes is selected geometrically, before reading either field. -/
theorem gauge_extension_thermal_plaquette_budget (b : Site n) :
    ∃ cells : Edge (Site n) → List (List Axis × Axis × Axis),
      (∀ e, (cells e).length ≤ returnReceiptCap (returnChartLength b e.1 + 1)) ∧
      ∀ U V : Config SUtwo n, ∃ t : Site n → SUtwo.El,
        ∀ e : Edge (Site n), (e.1 e.2-b e.2).val + 1 < n.val →
          ‖(Orient.lift (Lattice.gauge t U e) : ℍ[ℝ]) - Orient.lift (V e)‖^2 ≤
            4 * ((cells e).length : ℝ) * ∑ k : Fin (cells e).length,
              let cell := (cells e)[k]
              let x := stop b (positiveWalk cell.1)
              SUtwo.price (travel U x (square cell.2.1 cell.2.2)) +
                SUtwo.price (travel V x (square cell.2.1 cell.2.2)) := by
  obtain ⟨cells,count,charge⟩ := gauge_extension_ordered_thermal_plaquette_budget b
  exact ⟨cells,count,fun U V => ⟨orderedReturnFrame b U V,charge U V⟩⟩


variable {R : Type*} [AddCommGroup R] [One R]

/-- The oriented plaquette between the two orders of a pair of
signed steps. The address is the end of the common prefix. -/
def signedReturnPlaquette (d e : Step) : Walk :=
  [d,e] ++ reverse [e,d]

private theorem signed_pair_stop (b : Four R) (d e : Step) :
    stop b [d,e] = stop b [e,d] := by simp only [stop]; abel

/-- Each signed exchange of adjacent path steps pays exactly one
plaquette chord, independent of the common prefix and suffix. -/
theorem signed_return_exchange_cost (U : Links R SUtwo.El) (b : Four R)
    (pref tail : Walk) (d e : Step) :
    returnChord (travel U b ((pref ++ [d,e]) ++ tail)) (travel U b ((pref ++ [e,d]) ++ tail)) =
      returnChord (travel U (stop b pref) (signedReturnPlaquette d e)) 1 := by
  let x := stop b pref
  have ends : stop b (pref ++ [d,e]) = stop b (pref ++ [e,d]) := by
    rw [stop_append,stop_append,signed_pair_stop]
  rw [travel_append,travel_append (a := pref ++ [e,d]),ends,returnChord_right,
    travel_append,travel_append (a := pref),returnChord_left]
  change returnChord (travel U x [d,e]) (travel U x [e,d]) = _
  rw [signedReturnPlaquette,travel_append,signed_pair_stop,travel_reverse]
  rw [← returnChord_right (travel U x [e,d])⁻¹ (travel U x [d,e]) (travel U x [e,d]),
    mul_inv_cancel]

private theorem signed_return_move_to_front (d : Step) (L T pref : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ L.length ∧
      (∀ c ∈ cells, c.1.length ≤ pref.length + L.length) ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b (pref ++ (L ++ d :: T))) (travel U b (pref ++ d :: (L ++ T))) ≤
          (cells.map (fun c => returnChord
            (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  induction L generalizing pref with
  | nil =>
    refine ⟨[],by simp,by simp,fun U b => ?_⟩
    simp [returnChord]
  | cons e L ih =>
    obtain ⟨cells,len,span,h⟩ := ih (pref++[e])
    have located (c : Walk × Step × Step) (hc : c ∈ (pref,e,d)::cells) :
        c.1.length ≤ pref.length + (e::L).length := by
      rcases List.mem_cons.mp hc with eq|tail
      · subst c
        exact Nat.le_add_right _ _
      · have h := span c tail
        simpa only [List.length_append,List.length_cons,List.length_nil,zero_add,add_assoc,
          Nat.add_comm 1 L.length] using h
    refine ⟨(pref,e,d)::cells,by simpa using Nat.succ_le_succ len,located,fun U b => ?_⟩
    have h' := h U b
    have first : pref ++ ((e::L) ++ d::T) = (pref++[e]) ++ (L++d::T) := by simp
    have mid : (pref++[e]) ++ d::(L++T) = (pref++[e,d]) ++ (L++T) := by simp
    have last : pref ++ d::((e::L)++T) = (pref++[d,e]) ++ (L++T) := by simp
    rw [first,last]
    have tri := returnChord_triangle (travel U b ((pref++[e]) ++ (L++d::T)))
      (travel U b ((pref++[e,d]) ++ (L++T))) (travel U b ((pref++[d,e]) ++ (L++T)))
    rw [signed_return_exchange_cost] at tri
    rw [mid] at h'
    simpa only [List.map_cons,List.sum_cons,add_comm] using tri.trans (add_le_add h' le_rfl)

/-- Move each requested step to the front of the remaining word.
A reordering of length L needs no more than L² actual plaquette
receipts, even when the word repeats a step. -/
private theorem signed_return_permutation_budget_located {u v : Walk} (perm : u.Perm v) (pref : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ v.length^2 ∧
      (∀ c ∈ cells, c.1.length ≤ pref.length+v.length) ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b (pref ++ u)) (travel U b (pref ++ v)) ≤
          (cells.map (fun c => returnChord
            (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  induction v generalizing u pref with
  | nil =>
    have eq : u = [] := List.perm_nil.mp perm
    subst u
    exact ⟨[],by simp,by simp,fun U b => by simp [returnChord]⟩
  | cons d v ih =>
    have mem : d ∈ u := perm.symm.subset List.mem_cons_self
    obtain ⟨L,T,eq⟩ := List.append_of_mem mem
    subst u
    have pp : (L ++ T).Perm v := (List.perm_middle.symm.trans perm).cons_inv
    obtain ⟨first,hlen,firstSpan,hfirst⟩ := signed_return_move_to_front (R := R) d L T pref
    obtain ⟨last,klen,lastSpan,hlast⟩ := ih pp (pref++[d])
    have len := pp.length_eq
    simp only [List.length_append] at len
    refine ⟨first++last,?_,?_,fun U b => ?_⟩
    · simp only [List.length_append,List.length_cons]
      nlinarith only [len,hlen,klen,Nat.zero_le T.length]
    · intro c hc
      rcases List.mem_append.mp hc with front|back
      · have h := firstSpan c front
        simp only [List.length_cons]
        omega
      · have h := lastSpan c back
        simpa only [List.length_append,List.length_cons,List.length_nil,zero_add,add_assoc,
          Nat.add_comm 1 v.length] using h
    · simp only [List.map_append,List.sum_append]
      have hk := hlast U b
      have middle : (pref++[d]) ++ (L++T) = pref ++ d::(L++T) := by simp
      have done_ : (pref++[d]) ++ v = pref ++ d::v := by simp
      rw [middle,done_] at hk
      exact (returnChord_triangle _ (travel U b (pref++d::(L++T))) _).trans
        (add_le_add (hfirst U b) hk)

theorem signed_return_permutation_budget_bounded {u v : Walk} (perm : u.Perm v) (pref : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ v.length^2 ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b (pref ++ u)) (travel U b (pref ++ v)) ≤
          (cells.map (fun c => returnChord
            (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  obtain ⟨cells,len,_,pay⟩ := signed_return_permutation_budget_located (R := R) perm pref
  exact ⟨cells,len,pay⟩

/-- Move a whole return segment across the common source segment.
Only crossings between the two segments contribute plaquette receipts. -/
theorem signed_return_block_exchange_budget (P Q pref tail : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ P.length*Q.length ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b (pref ++ (P ++ Q ++ tail)))
          (travel U b (pref ++ (Q ++ P ++ tail))) ≤
            (cells.map (fun c => returnChord
              (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  induction Q generalizing pref with
  | nil =>
      refine ⟨[],by simp,?_⟩
      intro U b
      simp [returnChord]
  | cons d Q ih =>
      obtain ⟨front,hfront,_,cfront⟩ := signed_return_move_to_front (R := R) d P (Q++tail) pref
      obtain ⟨rest,hrest,crest⟩ := ih (pref++[d])
      refine ⟨front++rest,?_ ,?_⟩
      · simp only [List.length_append,List.length_cons,mul_add,mul_one]
        omega
      · intro U b
        have a := cfront U b
        have z := crest U b
        simp only [List.append_assoc,List.cons_append] at a z ⊢
        rw [List.map_append,List.sum_append]
        exact (returnChord_triangle _ _ _).trans (add_le_add a z)

private theorem travel_cancel_signed_pair (U : Links R SUtwo.El) (b : Four R)
    (d : Step) (pref tail : Walk) :
    travel U b ((pref ++ [d,d.rev]) ++ tail) = travel U b (pref ++ tail) := by
  rw [List.append_assoc,travel_append,travel_append (a := pref)]
  simp [travel,Step.vec_rev]

private def groupedAxisWord (w : Walk) (d : Axis) : Walk :=
  List.replicate (w.count (posDir d)) (posDir d) ++ List.replicate (w.count (negDir d)) (negDir d)

private def groupedSignedWord (w : Walk) : Walk :=
  groupedAxisWord w 0 ++ groupedAxisWord w 1 ++ groupedAxisWord w 2 ++ groupedAxisWord w 3

private theorem grouped_signed_word_perm (w : Walk) : w.Perm (groupedSignedWord w) := by
  rw [List.perm_iff_count]
  rintro ⟨d,neg|neg⟩ <;> fin_cases d <;>
    simp [groupedSignedWord,groupedAxisWord,List.count_append,List.count_replicate,posDir,negDir]

private def reducedAxisWord (w : Walk) (d : Axis) : Walk :=
  List.replicate (w.count (posDir d) - w.count (negDir d)) (posDir d) ++
    List.replicate (w.count (negDir d) - w.count (posDir d)) (negDir d)

/-- The four oriented displacement powers. They retain all winding.
No spatial or temporal plaquettes enter this part of the normal form. -/
def signedReturnNormalWord (w : Walk) : Walk :=
  reducedAxisWord w 0 ++ reducedAxisWord w 1 ++ reducedAxisWord w 2 ++ reducedAxisWord w 3

private theorem travel_cancel_axis_overlap (U : Links R SUtwo.El) (b : Four R)
    (d : Axis) (p q : ℕ) (tail : Walk) :
    travel U b ((List.replicate p (posDir d) ++ List.replicate q (negDir d)) ++ tail) =
      travel U b ((List.replicate (p-q) (posDir d) ++ List.replicate (q-p) (negDir d)) ++ tail) := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    cases q with
    | zero => simp
    | succ q =>
      have words :
          ((List.replicate (p+1) (posDir d) ++ List.replicate (q+1) (negDir d)) ++ tail) =
            ((List.replicate p (posDir d) ++ [posDir d,(posDir d).rev]) ++
              (List.replicate q (negDir d) ++ tail)) := by
        rw [List.replicate_succ',List.replicate_succ,Step.rev_pos]
        simp [List.append_assoc]
      rw [words,travel_cancel_signed_pair,← List.append_assoc,ih]
      simp

private theorem travel_grouped_signed_word_eq_normal (U : Links R SUtwo.El)
    (b : Four R) (w : Walk) :
    travel U b (groupedSignedWord w) = travel U b (signedReturnNormalWord w) := by
  unfold groupedSignedWord signedReturnNormalWord
  have eq (d : Axis) (x : Four R) (tail : Walk) :
      travel U x (groupedAxisWord w d ++ tail) =
        travel U x (reducedAxisWord w d ++ tail) :=
    travel_cancel_axis_overlap U x d _ _ tail
  simp only [List.append_assoc]
  rw [eq]
  rw [travel_append,travel_append (a := reducedAxisWord w 0),eq]
  rw [travel_append,travel_append (a := reducedAxisWord w 1),eq]
  rw [travel_append,travel_append (a := reducedAxisWord w 2)]
  have last := eq 3 (stop (stop (stop b (reducedAxisWord w 0)) (reducedAxisWord w 1))
    (reducedAxisWord w 2)) []
  simp only [List.append_nil] at last
  rw [last]

/-- A signed walk splits into actual oriented plaquette receipts
and its four displacement powers. This applies with integer time
coordinates and with periodic spatial coordinates. -/
private theorem signed_return_filling_budget_located (w : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ w.length^2 ∧
      (∀ c ∈ cells, c.1.length ≤ w.length) ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b w) (travel U b (signedReturnNormalWord w)) ≤
          (cells.map (fun c => returnChord
            (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  let perm := grouped_signed_word_perm w
  obtain ⟨cells,len,span,h⟩ := signed_return_permutation_budget_located (R := R) perm []
  rw [← perm.length_eq] at len span
  exact ⟨cells,len,(by simpa using span),fun U b => by
    simpa only [List.nil_append,travel_grouped_signed_word_eq_normal] using h U b⟩


theorem signed_return_filling_budget (w : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ w.length^2 ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b w) (travel U b (signedReturnNormalWord w)) ≤
          (cells.map (fun c => returnChord
            (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1)).sum := by
  obtain ⟨cells,len,_,pay⟩ := signed_return_filling_budget_located (R := R) w
  exact ⟨cells,len,pay⟩

/-- The lower corner of an oriented unit-square occurrence. -/
def signedPlaquetteCorner (x : Four R) (d e : Step) : Four R :=
  x - (if d.neg then step d.dir else 0) - (if e.neg then step e.dir else 0)

/-- Orientation and choice of base vertex do not change a plaquette's
Wilson price. This identifies the signed receipts with ordinary faces,
with the actual lower corner even when a step goes backwards. -/
theorem signed_plaquette_price (U : Links R SUtwo.El) (x : Four R) (d e : Step) :
    SUtwo.price (travel U x (signedReturnPlaquette d e)) =
      SUtwo.price (travel U (signedPlaquetteCorner x d e) (square d.dir e.dir)) := by
  rcases d with ⟨i,di⟩
  rcases e with ⟨j,ej⟩
  cases di <;> cases ej
  · simp [signedPlaquetteCorner,signedReturnPlaquette,reverse,square,posDir,negDir,Step.rev]
  · let r := x - step j
    have hx : x = r + step j := by dsimp [r]; abel
    have corner : signedPlaquetteCorner x (posDir i) (negDir j) = r := by
      simp [signedPlaquetteCorner,posDir,negDir,r]
    change SUtwo.price (travel U x (signedReturnPlaquette (posDir i) (negDir j))) =
      SUtwo.price (travel U (signedPlaquetteCorner x (posDir i) (negDir j)) (square i j))
    rw [corner]
    have a : travel U x (signedReturnPlaquette (posDir i) (negDir j)) =
        (U (r,j))⁻¹ * (travel U r (square i j))⁻¹ * U (r,j) := by
      rw [hx]
      simp [signedReturnPlaquette,reverse,travel,square]
      have h₁ : r + step j + step i - step j = r + step i := by abel
      have h₂ : r + step j + step i + -step j - step i = r := by abel
      have h₃ : r + step j + step i + -step j + -step i = r := by abel
      have h₄ : r + step i + step j - step i = r + step j := by abel
      have h₅ : r + step i + step j + -step i - step j = r := by abel
      simp only [h₁,h₂,h₃,h₄,h₅]
      group
    rw [a]
    simpa only [inv_inv,SUtwo.price_inv] using
      SUtwo.price_conj (U (r,j))⁻¹ (travel U r (square i j))⁻¹
  · let r := x - step i
    have hx : x = r + step i := by dsimp [r]; abel
    have corner : signedPlaquetteCorner x (negDir i) (posDir j) = r := by
      simp [signedPlaquetteCorner,posDir,negDir,r]
    change SUtwo.price (travel U x (signedReturnPlaquette (negDir i) (posDir j))) =
      SUtwo.price (travel U (signedPlaquetteCorner x (negDir i) (posDir j)) (square i j))
    rw [corner]
    have a : travel U x (signedReturnPlaquette (negDir i) (posDir j)) =
        (U (r,i))⁻¹ * (travel U r (square i j))⁻¹ * U (r,i) := by
      rw [hx]
      simp [signedReturnPlaquette,reverse,travel,square]
      have h₃ : r + step j + step i - step j = r + step i := by abel
      have h₄ : r + step i + step j - step i = r + step j := by abel
      have h₅ : r + step i + step j + -step i - step j = r := by abel
      simp only [h₃,h₄,h₅]
      group
    rw [a]
    simpa only [inv_inv,SUtwo.price_inv] using
      SUtwo.price_conj (U (r,i))⁻¹ (travel U r (square i j))⁻¹
  · let r := x - step i - step j
    have hx : x = r + step i + step j := by dsimp [r]; abel
    have corner : signedPlaquetteCorner x (negDir i) (negDir j) = r := rfl
    change SUtwo.price (travel U x (signedReturnPlaquette (negDir i) (negDir j))) =
      SUtwo.price (travel U (signedPlaquetteCorner x (negDir i) (negDir j)) (square i j))
    rw [corner]
    have a : travel U x (signedReturnPlaquette (negDir i) (negDir j)) =
        (U (r,i)*U (r+step i,j))⁻¹ * travel U r (square i j) * (U (r,i)*U (r+step i,j)) := by
      rw [hx]
      simp [signedReturnPlaquette,reverse,travel,square]
      have h₁ : r + step i + step j - step i = r + step j := by abel
      have h₂ : r + step i + step j + -step i - step j = r := by abel
      have h₃ : r + step i + step j + -step i + -step j = r := by abel
      simp only [h₁,h₂,h₃]
      group
    rw [a]
    simpa only [inv_inv] using
      SUtwo.price_conj (U (r,i)*U (r+step i,j))⁻¹ (travel U r (square i j))

theorem return_chord_identity_sq (u : SUtwo.El) :
    returnChord u 1 ^ 2 = 2*SUtwo.price u := by
  unfold returnChord
  have lift1 : (Orient.lift (1 : SUtwo.El) : ℍ[ℝ]) = 1 := by
    let a := (Orient.lift (1 : SUtwo.El) : ℍ[ℝ])
    have aa : a = a*a := by simpa only [mul_one] using Orient.lift_mul (1 : SUtwo.El) 1
    have a0 : a ≠ 0 := by
      have h : ‖a‖ = 1 := Orient.lift_norm _
      exact norm_ne_zero_iff.mp (by linarith)
    exact mul_left_cancel₀ a0 (aa.symm.trans (mul_one a).symm)
  rw [lift1, norm_sub_sq_real, Orient.lift_norm, norm_one, Quaternion.inner_def]
  have h := Bridge.price_Φ (Orient.lift u)
  rw [Orient.Φ_lift] at h
  simp only [star_one,mul_one] at *
  linarith only [h]

/-- The squared cost of eliminating the signed steps is paid by the
sum of ordinary Wilson plaquette prices, with the precise number of
receipts as the Cauchy factor. The four winding powers are left intact. -/
theorem signed_return_filling_squared_budget_located (w : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ w.length^2 ∧
      (∀ c ∈ cells, c.1.length ≤ w.length) ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b w) (travel U b (signedReturnNormalWord w))^2 ≤
          2 * (cells.length : ℝ) * (cells.map (fun c =>
            SUtwo.price (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir)))).sum := by
  obtain ⟨cells,len,span,h⟩ := signed_return_filling_budget_located (R := R) w
  refine ⟨cells,len,span,fun U b => ?_⟩
  let p := fun c : Walk × Step × Step =>
    returnChord (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1
  have e := pow_le_pow_left₀ (norm_nonneg _) (h U b) 2
  have listSum (f : Walk × Step × Step → ℝ) :
      (∑ j : Fin cells.length, f cells[j]) = (cells.map f).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map cells f
  have t : ((cells.map p).sum)^2 ≤ (cells.length : ℝ) * (cells.map fun c => (p c)^2).sum := by
    have hh := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin cells.length => p cells[j])
    rw [listSum p, listSum (fun c => (p c)^2), Finset.card_univ, Fintype.card_fin] at hh
    exact hh
  refine e.trans (t.trans_eq ?_)
  simp only [p,return_chord_identity_sq,signed_plaquette_price]
  rw [List.sum_map_mul_left]
  ring


theorem signed_return_filling_squared_budget (w : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ w.length^2 ∧
      ∀ (U : Links R SUtwo.El) (b : Four R),
        returnChord (travel U b w) (travel U b (signedReturnNormalWord w))^2 ≤
          2 * (cells.length : ℝ) * (cells.map (fun c =>
            SUtwo.price (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir)))).sum := by
  obtain ⟨cells,len,_,pay⟩ := signed_return_filling_squared_budget_located (R := R) w
  exact ⟨cells,len,pay⟩

/-- Integer displacement of the signed word in one coordinate. Its
reduction modulo the side length is the actual torus displacement. -/
def signedAxisDisplacement (w : Walk) (d : Axis) : ℤ :=
  (w.count (posDir d) : ℤ) - w.count (negDir d)

theorem signed_stop_coordinate (b : Site n) (w : Walk) (d : Axis) :
    stop b w d = b d + (signedAxisDisplacement w d : Per n) := by
  induction w generalizing b with
  | nil => simp [stop,signedAxisDisplacement]
  | cons u w ih =>
    simp only [stop,ih,Pi.add_apply,signedAxisDisplacement]
    rcases u with ⟨i,neg|neg⟩ <;> by_cases hi : d = i
    all_goals
      simp [hi,eq_comm,Step.vec,step_apply,posDir,negDir] <;> ring

/-- Each remaining displacement power of a closed torus return is a
whole winding. Contractible returns have all four powers zero. -/
theorem signed_return_closed_winding (b : Site n) (w : Walk) (closed : stop b w = b) (d : Axis) :
    (n.val : ℤ) ∣ signedAxisDisplacement w d := by
  have eq := signed_stop_coordinate b w d
  rw [closed] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (add_right_inj (a := b d) |>.mp (eq.symm.trans (add_zero (b d)).symm))

theorem signed_return_normal_word_empty_of_zero_displacement (w : Walk)
    (zero : ∀ d, signedAxisDisplacement w d = 0) :
    signedReturnNormalWord w = [] := by
  have eq (d) : w.count (posDir d) = w.count (negDir d) := by
    have h := zero d
    unfold signedAxisDisplacement at h
    omega
  simp [signedReturnNormalWord,reducedAxisWord,eq]


private theorem signed_axis_displacement_append (P Q : Walk) (d : Axis) :
    signedAxisDisplacement (P++Q) d = signedAxisDisplacement P d + signedAxisDisplacement Q d := by
  simp [signedAxisDisplacement,List.count_append]
  ring

private theorem signed_axis_displacement_reverse (P : Walk) (d : Axis) :
    signedAxisDisplacement (reverse P) d = -signedAxisDisplacement P d := by
  have inj : Function.Injective Step.rev := by
    intro e f h
    rcases e with ⟨i,b⟩
    rcases f with ⟨j,c⟩
    cases b <;> cases c <;> simp_all [Step.rev]
  have hp : (reverse P).count (posDir d) = P.count (negDir d) := by
    unfold reverse
    rw [← Step.rev_neg,List.count_map_of_injective _ _ inj _,List.count_reverse]
  have hn : (reverse P).count (negDir d) = P.count (posDir d) := by
    unfold reverse
    rw [← Step.rev_pos,List.count_map_of_injective _ _ inj _,List.count_reverse]
  unfold signedAxisDisplacement
  rw [hp,hn]
  ring

/-- The signed closure of the common-source pair with the return
segment attached at opposite ends. Its displacement vanishes in the
integer lift, even when either segment winds on the torus. -/
def signedSwapClosure (P Q : Walk) : Walk := (P++Q) ++ reverse (Q++P)

theorem signed_swap_closure_displacement (P Q : Walk) (d : Axis) :
    signedAxisDisplacement (signedSwapClosure P Q) d = 0 := by
  simp only [signedSwapClosure,signed_axis_displacement_append,signed_axis_displacement_reverse]
  ring

theorem signed_swap_closure_closed (P Q : Walk) (b : Site n) :
    stop b (signedSwapClosure P Q) = b := by
  funext d
  simp [signed_stop_coordinate,signed_swap_closure_displacement]

/-- The closed comparison pays only the plaquettes crossed by the
two ordered segments. It has no residual winding term. -/
theorem signed_swap_closure_plaquette_budget (P Q : Walk) :
    ∃ cells : List (Walk × Step × Step), cells.length ≤ P.length*Q.length ∧
      ∀ (U : Links (Per n) SUtwo.El) (b : Site n),
        returnChord (travel U b (signedSwapClosure P Q)) 1 ^ 2 ≤
          2*(cells.length : ℝ)*(cells.map (fun c =>
            SUtwo.price (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir)))).sum := by
  obtain ⟨cells,len,pay⟩ := signed_return_block_exchange_budget (R := Per n) P Q [] []
  refine ⟨cells,len,fun U b => ?_⟩
  have ends : stop b (P++Q) = stop b (Q++P) := by
    funext d
    simp only [signed_stop_coordinate,signed_axis_displacement_append,add_comm
      (signedAxisDisplacement P d) (signedAxisDisplacement Q d)]
  have word : travel U b (signedSwapClosure P Q) =
      travel U b (P++Q)*(travel U b (Q++P))⁻¹ := by
    unfold signedSwapClosure
    rw [travel_append,ends,travel_reverse]
  have chord : returnChord (travel U b (signedSwapClosure P Q)) 1 =
      returnChord (travel U b (P++Q)) (travel U b (Q++P)) := by
    rw [word,← show travel U b (Q++P)*(travel U b (Q++P))⁻¹ = 1 by simp]
    exact returnChord_right _ _ _
  let f := fun c : Walk × Step × Step =>
    returnChord (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1
  have first : returnChord (travel U b (signedSwapClosure P Q)) 1 ≤ (cells.map f).sum := by
    rw [chord]
    simpa only [List.nil_append,List.append_nil] using pay U b
  have listSum (g : Walk × Step × Step → ℝ) :
      (∑ j : Fin cells.length,g cells[j]) = (cells.map g).sum := by
    rw [← List.sum_ofFn]
    congr
    exact List.ofFn_getElem_eq_map cells g
  have cap : ((cells.map f).sum)^2 ≤ (cells.length : ℝ)*(cells.map fun c => (f c)^2).sum := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin cells.length => f cells[j])
    rw [listSum f,listSum (fun c => (f c)^2),Finset.card_univ,Fintype.card_fin] at h
    exact h
  refine (pow_le_pow_left₀ (norm_nonneg _) first 2).trans (cap.trans_eq ?_)
  simp only [f,return_chord_identity_sq,signed_plaquette_price]
  rw [List.sum_map_mul_left]
  ring


/-- Reusing the same plaquette in two different frames only costs
the product of the frame discrepancy and the curvature chord. -/
theorem return_chord_conjugate_same_face_le (g h u : SUtwo.El) :
    returnChord (g*u*g⁻¹) (h*u*h⁻¹) ≤
      2*returnChord g h*returnChord u 1 := by
  have lift_one : (Orient.lift (1 : SUtwo.El) : ℍ[ℝ]) = 1 := by
    let L := (Orient.lift (1 : SUtwo.El) : ℍ[ℝ])
    have nz : L ≠ 0 := norm_ne_zero_iff.mp (by rw [Orient.lift_norm]; norm_num)
    have h := Orient.lift_mul (1 : SUtwo.El) 1
    rw [mul_one] at h
    exact mul_left_cancel₀ nz (h.symm.trans (mul_one L).symm)
  let G := (Orient.lift g : ℍ[ℝ])
  let H := (Orient.lift h : ℍ[ℝ])
  let U := (Orient.lift u : ℍ[ℝ])
  have G1 : G*star G = 1 := by
    dsimp [G]
    rw [← Orient.lift_inv,← Orient.lift_mul,mul_inv_cancel,lift_one]
  have H1 : H*star H = 1 := by
    dsimp [H]
    rw [← Orient.lift_inv,← Orient.lift_mul,mul_inv_cancel,lift_one]
  have e : G*U*star G-H*U*star H =
      (G-H)*(U-1)*star G + H*(U-1)*(star G-star H) := by
    calc
      _ = (G*U*star G-G*star G)-(H*U*star H-H*star H) := by rw [G1,H1]; abel
      _ = _ := by noncomm_ring
  unfold returnChord
  rw [Orient.lift_mul,Orient.lift_mul,Orient.lift_inv,
    Orient.lift_mul,Orient.lift_mul,Orient.lift_inv,lift_one]
  change ‖G*U*star G-H*U*star H‖ ≤ 2*‖G-H‖*‖U-1‖
  rw [e]
  refine (norm_add_le _ _).trans_eq ?_
  have gn : ‖G‖ = 1 := Orient.lift_norm g
  have hn : ‖H‖ = 1 := Orient.lift_norm h
  simp only [norm_mul,_root_.norm_star,← star_sub,gn,hn,mul_one,one_mul]
  ring

/-- Two cuts can use the same original plaquette even when their
paths transport it in different frames. The new error is charged
to the closed comparison of the two paths, multiplied by that
plaquette's curvature. -/
theorem transported_square_reuse_le_closed_return
    (U : Links (Per n) SUtwo.El) (b : Site n) (P Q : Walk)
    (t : stop b P = stop b Q) (i j : Axis) :
    returnChord (travel U b ((P++square i j)++reverse P))
      (travel U b ((Q++square i j)++reverse Q)) ≤
        2*returnChord (travel U b (P++reverse Q)) 1 *
          returnChord (travel U (stop b P) (square i j)) 1 := by
  have loop (L : Walk) : travel U b ((L++square i j)++reverse L) =
      travel U b L * travel U (stop b L) (square i j) * (travel U b L)⁻¹ := by
    rw [travel_append,stop_append,square_stop,travel_append,travel_reverse]
  rw [loop P,loop Q,← t,travel_append,t,travel_reverse]
  have e : returnChord (travel U b P*(travel U b Q)⁻¹) 1 =
      returnChord (travel U b P) (travel U b Q) := by
    rw [← show travel U b Q*(travel U b Q)⁻¹ = 1 by simp]
    exact returnChord_right _ _ _
  rw [e]
  exact return_chord_conjugate_same_face_le _ _ _


/-- When the other three signed reads of a plaquette agree, its
remaining link is paid by the two actual curvatures. This applies
to an exterior side of a cut without charging a separate source
disagreement on that side. -/
theorem wilson_fourth_link_paid_by_plaquette
    (U V : Config SUtwo n) (f : Face (Per n)) (k : Fin 4)
    (match₁ : U (Orient.flink f (k+1)) = V (Orient.flink f (k+1)))
    (match₂ : U (Orient.flink f (k+2)) = V (Orient.flink f (k+2)))
    (match₃ : U (Orient.flink f (k+3)) = V (Orient.flink f (k+3))) :
    returnChord (U (Orient.flink f k)) (V (Orient.flink f k)) ^ 2 ≤
      4*(SUtwo.price (faceValue U f)+SUtwo.price (faceValue V f)) := by
  let l := Orient.flink f k
  let P (X : Config SUtwo n) := star (Orient.squat X f k)
  have one (X : Config SUtwo n) : ‖(Orient.lift (X l) : ℍ[ℝ])-P X‖^2 =
      2*SUtwo.price (faceValue X f) := by
    have pair := Orient.pairing_Φ (Orient.lift (X l)) (Orient.squat X f k)
      (Orient.staple X f k) (Orient.staple_q X f k)
    rw [Orient.Φ_lift,← Orient.staple_trace X f k] at pair
    change ‖(Orient.lift (X l) : ℍ[ℝ])-P X‖^2 =
      2*(1-(SUtwo.mat (faceValue X f)).trace.re / (SUtwo.repDim:ℝ))
    rw [pair,norm_sub_sq_real,Orient.lift_norm]
    have p1 : ‖P X‖ = 1 := by
      unfold P
      rw [norm_star,Orient.squat_norm]
    rw [p1]
    ring
  have eq : P U = P V := by
    have h := Orient.squat_diff U V f k
    unfold Orient.fbound at h
    simp only [Orient.dq_shared U V f _ match₁,Orient.dq_shared U V f _ match₂,
      Orient.dq_shared U V f _ match₃,zero_mul,add_zero] at h
    have zero := le_antisymm h (norm_nonneg _)
    exact congrArg star (sub_eq_zero.mp (norm_eq_zero.mp zero))
  let a := ‖(Orient.lift (U l) : ℍ[ℝ])-P U‖
  let b := ‖(Orient.lift (V l) : ℍ[ℝ])-P V‖
  have tri : returnChord (U l) (V l) ≤ a+b := by
    unfold returnChord a b
    rw [← eq,norm_sub_rev (Orient.lift (V l) : ℍ[ℝ])]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have sq := pow_le_pow_left₀ (norm_nonneg _) tri 2
  have u := one U
  have v := one V
  change a^2 = _ at u
  change b^2 = _ at v
  change ‖(Orient.lift (U l) : ℍ[ℝ])-Orient.lift (V l)‖^2 ≤
    4*(SUtwo.price (faceValue U f)+SUtwo.price (faceValue V f))
  nlinarith only [sq,u,v,sq_nonneg (a-b)]

end Foundations.Substitutions.WilsonTick
