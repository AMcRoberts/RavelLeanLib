import Mathlib.Data.Nat.Log
import Foundations.Substitutions.Dynamics.NoRealTrap
import Foundations.Substitutions.Dynamics.LevelBalance
import Foundations.Substitutions.WilsonTick.ReturnPathExtension
import YM.Lattice.Subdivision
import YM.Lattice.MatrixSubdivision
import Foundations.Substitutions.Dynamics.PisotPrimitive
import Foundations.Substitutions.Dynamics.ResetBranching
import Foundations.Substitutions.Dynamics.TileChains
import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Ordered Wilson return transport under the same geometric
subdivision used to embed coarse sites. Works for scalar tori and
for the nonunit matrix period lattices. -/

namespace Foundations.Substitutions.WilsonTick
open YM YM.Lattice YM.Wilson YM.Next.Foundations

private def replaceReturnStep (edgePath : Axis → Walk) (d : Step) : Walk :=
  if d.neg then reverse (edgePath d.dir) else edgePath d.dir

/-- Refine a return by expanding each oriented edge at its occurrence. -/
def refineReturnWalk (edgePath : Axis → Walk) (w : Walk) : Walk :=
  w.flatMap (replaceReturnStep edgePath)

/-- The links on the parent graph are actual ordered transports on
the refined graph. -/
def pullReturnField {R S H : Type*} [AddCommGroup S] [One S] [Group H]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (U : Links S H) : Links R H :=
  fun e => travel U (embed e.1) (edgePath e.2)

private theorem refineStep_stop {R S : Type*}
    [AddCommGroup R] [One R] [AddCommGroup S] [One S]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (endp : ∀ x i, stop (embed x) (edgePath i) = embed (x+step i))
    (x : Four R) (d : Step) :
    stop (embed x) (replaceReturnStep edgePath d) = embed (x+d.vec) := by
  rcases d with ⟨i, neg⟩
  cases neg
  · exact endp x i
  · change stop (embed x) (reverse (edgePath i)) = embed (x + -step i)
    have e := endp (x-step i) i
    rw [sub_add_cancel] at e
    rw [← e,reverse_stop,sub_eq_add_neg]

/-- Refinement commutes with continuation of the endpoint. -/
theorem refine_return_stop {R S : Type*}
    [AddCommGroup R] [One R] [AddCommGroup S] [One S]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (endp : ∀ x i, stop (embed x) (edgePath i) = embed (x+step i))
    (x : Four R) (w : Walk) :
    stop (embed x) (refineReturnWalk edgePath w) = embed (stop x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    change stop (embed x) (replaceReturnStep edgePath d ++ refineReturnWalk edgePath w) =
      embed (stop (x+d.vec) w)
    rw [stop_append,refineStep_stop embed edgePath endp,ih]

private theorem refineStep_read {R S H : Type*}
    [AddCommGroup R] [One R] [AddCommGroup S] [One S] [Group H]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (endp : ∀ x i, stop (embed x) (edgePath i) = embed (x+step i))
    (U : Links S H) (x : Four R) (d : Step) :
    travel U (embed x) (replaceReturnStep edgePath d) =
      d.read (pullReturnField embed edgePath U) x := by
  rcases d with ⟨i, neg⟩
  cases neg
  · rfl
  · change travel U (embed x) (reverse (edgePath i)) =
      (travel U (embed (x-step i)) (edgePath i))⁻¹
    have e := endp (x-step i) i
    rw [sub_add_cancel] at e
    rw [← e,travel_reverse]

/-- Reading a return and refining its actual ordered path commute,
including reversal and arbitrary continuation. -/
theorem refine_return_travel {R S H : Type*}
    [AddCommGroup R] [One R] [AddCommGroup S] [One S] [Group H]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (endp : ∀ x i, stop (embed x) (edgePath i) = embed (x+step i))
    (U : Links S H) (x : Four R) (w : Walk) :
    travel (pullReturnField embed edgePath U) x w =
      travel U (embed x) (refineReturnWalk edgePath w) := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    change d.read (pullReturnField embed edgePath U) x *
      travel (pullReturnField embed edgePath U) (x+d.vec) w =
        travel U (embed x) (replaceReturnStep edgePath d ++ refineReturnWalk edgePath w)
    rw [travel_append, refineStep_read embed edgePath endp,
      refineStep_stop embed edgePath endp, ih]

/-- Restricting the refined gauge to parent sites commutes with the
ordered return field. -/
theorem pull_return_gauge {R S H : Type*}
    [AddCommGroup R] [One R] [AddCommGroup S] [One S] [Group H]
    (embed : Four R → Four S) (edgePath : Axis → Walk)
    (endp : ∀ x i, stop (embed x) (edgePath i) = embed (x+step i))
    (U : Links S H) (q : Four S → H) :
    pullReturnField embed edgePath (Lattice.gauge q U) =
      Lattice.gauge (q ∘ embed) (pullReturnField embed edgePath U) := by
  funext p
  unfold pullReturnField
  rw [travel_gauge,endp]
  rfl

private theorem stop_shift {R : Type*} [AddCommGroup R] [One R]
    (shift x : Four R) (w : Walk) : stop (shift+x) w = shift + stop x w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih => simp only [stop,add_assoc,ih]

private theorem return_reverse_append (u v : Walk) :
    reverse (u ++ v) = reverse v ++ reverse u := by
  simp [reverse,List.reverse_append,List.map_append]

private theorem return_reverse_reverse (w : Walk) : reverse (reverse w) = w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have eq : reverse (d :: w) = reverse w ++ [d.rev] := by
      simp [reverse,List.reverse_cons,List.map_append]
    rw [eq,return_reverse_append,ih]
    have dd : d.rev.rev = d := by
      rcases d with ⟨i,h⟩
      cases h <;> rfl
    simp [reverse,dd]

private theorem replaceReturnStep_rev (paths : Axis → Walk) (d : Step) :
    replaceReturnStep paths d.rev = reverse (replaceReturnStep paths d) := by
  rcases d with ⟨i,h⟩
  cases h
  · rfl
  · exact (return_reverse_reverse (paths i)).symm

theorem refine_return_append (paths : Axis → Walk) (u v : Walk) :
    refineReturnWalk paths (u ++ v) = refineReturnWalk paths u ++ refineReturnWalk paths v :=
  List.flatMap_append

theorem refine_return_reverse (paths : Axis → Walk) (w : Walk) :
    refineReturnWalk paths (reverse w) = reverse (refineReturnWalk paths w) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have e : reverse (d :: w) = reverse w ++ [d.rev] := by
      simp [reverse,List.reverse_cons,List.map_append]
    rw [e,refine_return_append,ih]
    change reverse (refineReturnWalk paths w) ++ (replaceReturnStep paths d.rev ++ []) =
      reverse (replaceReturnStep paths d ++ refineReturnWalk paths w)
    rw [List.append_nil,replaceReturnStep_rev,return_reverse_append]

/-- Nested blocking substitutes words into words. The order is
retained, so no commutation of holonomies is assumed when scales
are composed. -/
theorem refine_return_compose (outer inner : Axis → Walk) (w : Walk) :
    refineReturnWalk outer (refineReturnWalk inner w) =
      refineReturnWalk (fun i => refineReturnWalk outer (inner i)) w := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    change refineReturnWalk outer (replaceReturnStep inner d ++ refineReturnWalk inner w) =
      replaceReturnStep (fun i => refineReturnWalk outer (inner i)) d ++
        refineReturnWalk (fun i => refineReturnWalk outer (inner i)) w
    rw [refine_return_append,ih]
    rcases d with ⟨i,neg⟩
    cases neg
    · rfl
    · simp only [replaceReturnStep,if_true,refine_return_reverse]


section Cubic

variable {c f : Side}

/-- The actual straight refinement of a cubic link. -/
def cubicReturnPath (g : Ratio c f) (i : Axis) : Walk :=
  List.replicate g.count.val (posDir i)

private theorem straight_stop {R : Type*} [AddCommGroup R] [One R]
    (x : Four R) (i : Axis) (m : ℕ) :
    stop x (List.replicate m (posDir i)) = x + m • step i := by
  induction m generalizing x with
  | zero => simp [stop]
  | succ m ih =>
    simp only [List.replicate_succ,stop,Step.vec_pos,ih,add_nsmul,one_nsmul]
    abel

theorem cubic_return_endpoint (g : Ratio c f) (x : Site c) (i : Axis) :
    stop (g.embed x) (cubicReturnPath g i) = g.embed (x+step i) := by
  have es : g.embed (step i) = g.count.val • (step i : Site f) := by
    rw [show (step i : Site c) = wrap c (step i : Cover) by
      ext j; simp [wrap,step_apply],
      g.embed_wrap,map_nsmul]
    congr 1
    ext j
    simp [wrap,step_apply]
  rw [cubicReturnPath,straight_stop,← es, ← g.root_embed, ← g.root_embed, ← g.root_embed, map_add]

/-- The physical Wilson field at a cubic parent scale. Its edge is
the ordered product along the actual fine segment. -/
def cubicReturnField (g : Ratio c f) (U : Config SUtwo f) : Config SUtwo c :=
  pullReturnField g.embed (cubicReturnPath g) U

theorem cubic_return_holonomy (g : Ratio c f) (U : Config SUtwo f) (b : Site c) (w : Walk) :
    travel (cubicReturnField g U) b w =
      travel U (g.embed b) (refineReturnWalk (cubicReturnPath g) w) :=
  refine_return_travel g.embed (cubicReturnPath g) (cubic_return_endpoint g) U b w

theorem cubic_return_is_closed_iff (g : Ratio c f) (b : Site c) (w : Walk) :
    stop (g.embed b) (refineReturnWalk (cubicReturnPath g) w) = g.embed b ↔
      stop b w = b := by
  rw [refine_return_stop g.embed (cubicReturnPath g) (cubic_return_endpoint g)]
  exact g.embed_injective.eq_iff

private theorem cubic_return_replicate (g : Ratio c f) (i : Axis) (m : ℕ) :
    refineReturnWalk (cubicReturnPath g) (List.replicate m (posDir i)) =
      List.replicate (m*g.count.val) (posDir i) := by
  induction m with
  | zero => simp [refineReturnWalk]
  | succ m ih =>
    rw [List.replicate_succ]
    change List.replicate g.count.val (posDir i) ++
      refineReturnWalk (cubicReturnPath g) (List.replicate m (posDir i)) = _
    rw [ih,Nat.succ_mul,add_comm (m*g.count.val) g.count.val,List.replicate_add]

/-- One primitive winding at the parent becomes one primitive
winding at the refined scale. Its word is longer; its winding
number is unchanged. -/
theorem cubic_return_primitive_winding (g : Ratio c f) (i : Axis) :
    refineReturnWalk (cubicReturnPath g) (List.replicate c.val (posDir i)) =
      List.replicate f.val (posDir i) := by
  rw [cubic_return_replicate,g.exact_size]

/-- The primitive return at the same base reads the same holonomy
before and after ordered blocking. -/
theorem cubic_winding_holonomy (g : Ratio c f) (U : Config SUtwo f) (b : Site c) (i : Axis) :
    travel (cubicReturnField g U) b (List.replicate c.val (posDir i)) =
      travel U (g.embed b) (List.replicate f.val (posDir i)) := by
  rw [cubic_return_holonomy,cubic_return_primitive_winding]


private theorem cubic_refine_positive (g : Ratio c f) (w : List Axis) :
    refineReturnWalk (cubicReturnPath g) (positiveWalk w) =
      positiveWalk (w.flatMap (List.replicate g.count.val)) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change cubicReturnPath g i ++ refineReturnWalk (cubicReturnPath g) (positiveWalk w) =
      positiveWalk (List.replicate g.count.val i ++ w.flatMap (List.replicate g.count.val))
    rw [ih]
    simp [cubicReturnPath,positiveWalk,List.map_append]

open scoped Quaternion in
/-- One parent plaquette exchange is paid by a rectangle of actual
fine plaquette exchanges. No new curvature relation is inserted at
subdivision. The fine return words and their order are fixed by the
parent square and the actual scale ratio. -/
theorem cubic_transported_square_budget (g : Ratio c f)
    (pref : List Axis) (i j : Axis) :
    ∃ cells : List (List Axis × Axis × Axis), cells.length = g.count.val^2 ∧
      ∀ (U V : Config SUtwo f) (b : Site c),
        ‖(Orient.lift (travel (cubicReturnField g V) b (transportedReturnSquare pref i j)) : ℍ[ℝ]) -
          (Orient.lift (travel (cubicReturnField g U) b (transportedReturnSquare pref i j)) : ℍ[ℝ])‖ ≤
            (cells.map (returnSquareDiscrepancy U V (g.embed b))).sum := by
  let m := g.count.val
  let pref' := pref.flatMap (List.replicate m)
  obtain ⟨cells,hc,h⟩ := rectangle_return_exchange_budget i j m m pref' []
  refine ⟨cells,by simpa only [pow_two] using hc,?_⟩
  intro U V b
  have R := relative_return_exchange_cost (cubicReturnField g U) (cubicReturnField g V) b pref [] i j
  simp only [List.append_nil] at R
  rw [← R]
  have expanded (x y : Axis) :
      refineReturnWalk (cubicReturnPath g) (positiveWalk (pref ++ [x,y])) =
        positiveWalk (pref' ++ List.replicate m x ++ List.replicate m y) := by
    rw [cubic_refine_positive]
    simp [pref',m,List.flatMap_append,List.append_assoc]
  unfold relativeRead
  simp_rw [cubic_return_holonomy,expanded]
  simpa only [relativeRead,List.append_nil] using h U V (g.embed b)

end Cubic

section Anisotropic

/-- The actual ordered fine route of a matrix-blocked positive edge. -/
def matrixReturnPath (g : MatrixRatio) (i : Axis) : Walk :=
  route 0 (g.blockMap (step i)) (Equiv.refl _)

theorem matrix_return_endpoint (g : MatrixRatio) (x : Cover) (i : Axis) :
    stop (g.blockMap x) (matrixReturnPath g i) = g.blockMap (x+step i) := by
  calc
    _ = stop (g.blockMap x+0) (matrixReturnPath g i) := by rw [add_zero]
    _ = _ := by rw [stop_shift, matrixReturnPath, route_end, map_add]

/-- Matrix substitution on an actual Wilson return field on the cover. -/
def matrixReturnField (g : MatrixRatio) (U : CoverConfig SUtwo) : CoverConfig SUtwo :=
  pullReturnField g.blockMap (matrixReturnPath g) U

theorem matrix_return_holonomy (g : MatrixRatio) (U : CoverConfig SUtwo)
    (b : Cover) (w : Walk) :
    travel (matrixReturnField g U) b w =
      travel U (g.blockMap b) (refineReturnWalk (matrixReturnPath g) w) :=
  refine_return_travel g.blockMap (matrixReturnPath g) (matrix_return_endpoint g) U b w

/-- Periodic closure is preserved and reflected: blocking cannot
turn a nonreturn into a return by passing to the fine quotient,
even for a nonunit matrix. -/
theorem matrix_return_is_closed_iff (g : MatrixRatio) (b : Cover) (w : Walk) :
    (stop (g.blockMap b) (refineReturnWalk (matrixReturnPath g) w) : g.Fine) =
      (g.blockMap b : g.Fine) ↔ (stop b w : g.Coarse) = (b : g.Coarse) := by
  rw [refine_return_stop g.blockMap (matrixReturnPath g) (matrix_return_endpoint g)]
  change g.embed (stop b w : g.Coarse) = g.embed (b : g.Coarse) ↔ _
  exact g.embed_injective.eq_iff

/-- The fine period lattice is precisely the embedded coarse period
lattice. Ordered pullback of a periodic Wilson field therefore
descends to the actual parent torus. -/
theorem pull_matrix_return_field_periodic (g : MatrixRatio) (paths : Axis → Walk)
    (U : CoverConfig SUtwo) (periodic : ∀ q ∈ g.fineΛ, ∀ x i, U (x+q,i) = U (x,i)) :
    ∀ q ∈ g.Λ, ∀ x i, pullReturnField g.blockMap paths U (x+q,i) =
      pullReturnField g.blockMap paths U (x,i) := by
  intro q hq x i
  have qmem : g.blockMap q ∈ g.fineΛ := ⟨q,hq,rfl⟩
  have travel_period (x : Cover) (w : Walk) :
      travel U (x+g.blockMap q) w = travel U x w := by
    induction w generalizing x with
    | nil => rfl
    | cons d p ih =>
      have head : d.read U (x+g.blockMap q) = d.read U x := by
        rcases d with ⟨j,neg⟩
        cases neg
        · exact periodic _ qmem x j
        · change (U ((x+g.blockMap q)-step j,j))⁻¹ = (U (x-step j,j))⁻¹
          rw [show (x+g.blockMap q)-step j = (x-step j)+g.blockMap q by abel,
            periodic _ qmem]
      simp only [travel, head]
      rw [show x+g.blockMap q+d.vec = (x+d.vec)+g.blockMap q by abel,ih]
  unfold pullReturnField
  change travel U (g.blockMap (x+q)) (paths i) = _
  rw [map_add,travel_period]

theorem matrix_return_field_periodic (g : MatrixRatio) (U : CoverConfig SUtwo)
    (periodic : ∀ q ∈ g.fineΛ, ∀ x i, U (x+q,i) = U (x,i)) :
    ∀ q ∈ g.Λ, ∀ x i, matrixReturnField g U (x+q,i) = matrixReturnField g U (x,i) :=
  pull_matrix_return_field_periodic g (matrixReturnPath g) U periodic


end Anisotropic

section Substitution

variable (σ : PisotSpec.Subst 4)

/-- The Wilson edge at depth `k` follows the actual occurrence word
of the substitution. It does not replace the word by its count vector
when reading the noncommutative return. -/
def substitutionReturnPath (k : ℕ) (i : Axis) : Walk :=
  positiveWalk (σ.iter k i)

private theorem positive_cover_stop_count (x : Cover) (w : List Axis) (i : Axis) :
    stop x (positiveWalk w) i = x i + (w.count i : ℤ) := by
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

/-- Taking two substitution depths gives the same ordered Wilson
path as applying their word refinements in sequence. -/
theorem substitution_return_path_compose (k m : ℕ) (i : Axis) :
    refineReturnWalk (substitutionReturnPath σ m) (substitutionReturnPath σ k i) =
      substitutionReturnPath σ (k+m) i := by
  have expand (w : List Axis) :
      refineReturnWalk (substitutionReturnPath σ m) (positiveWalk w) =
        positiveWalk (w.flatMap (σ.iter m)) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change substitutionReturnPath σ m a ++
        refineReturnWalk (substitutionReturnPath σ m) (positiveWalk w) = _
      rw [ih,List.flatMap_cons]
      exact List.map_append.symm
  unfold substitutionReturnPath
  rw [show refineReturnWalk (fun i => positiveWalk (σ.iter m i)) (positiveWalk (σ.iter k i)) =
    positiveWalk ((σ.iter k i).flatMap (σ.iter m)) from expand _]
  rw [σ.iter_add]

/-- A literal Pisot child anchor is the endpoint of the same prefix
walk used for Wilson transport. This uses the occurrence index, so
two occurrences of the same letter still have their own positions. -/
theorem substitution_occurrence_anchor (k : ℕ) (Q : PisotSpec.ResetBranching.Tile 4)
    (j : Fin (σ.iter k Q.1).length) :
    PisotSpec.ResetBranching.Below σ k Q
      ((σ.iter k Q.1).get j,
        stop ((σ.mat^k).mulVec Q.2) (positiveWalk ((σ.iter k Q.1).take j.val))) := by
  have place :
      stop ((σ.mat^k).mulVec Q.2) (positiveWalk ((σ.iter k Q.1).take j.val)) =
        (σ.mat^k).mulVec Q.2 + PisotSpec.OrderedResidueSupport.cut (σ.iter k Q.1) j.val := by
    funext i
    exact positive_cover_stop_count _ _ i
  exact ⟨j.val,j.isLt,by rw [place]; simp⟩

end Substitution

/-- Go forward in one ordering and return in the other. This is the
same exchange of a literal source word and a return segment used by
`NoRealTrap`. The two legs need not close separately. -/
def exchangedReturnWalk (u v : List Axis) : Walk :=
  positiveWalk (u++v) ++ reverse (positiveWalk (v++u))

private theorem exchanged_return_common_end (b : Cover) (u v : List Axis) :
    stop b (positiveWalk (u++v)) = stop b (positiveWalk (v++u)) := by
  funext i
  simp only [positive_cover_stop_count,List.count_append]
  rw [Nat.add_comm (u.count i) (v.count i)]

/-- One and the same word exchange closes the signed Pisot chain
and the corresponding Wilson comparison path. -/
theorem pisot_wilson_word_exchange_closed (b : Cover) (u v : List Axis) :
    PisotSpec.TileChains.bd
      (PisotSpec.TileChains.chain (u++v) b - PisotSpec.TileChains.chain (v++u) b) = 0 ∧
      stop b (exchangedReturnWalk u v) = b := by
  constructor
  · rw [PisotSpec.TileChains.bd_sub,PisotSpec.TileChains.bd_chain,PisotSpec.TileChains.bd_chain,
      PisotSpec.Subst.ab_append,PisotSpec.Subst.ab_append,
      add_comm (PisotSpec.Subst.ab u) (PisotSpec.Subst.ab v),sub_self]
  · unfold exchangedReturnWalk
    rw [stop_append,exchanged_return_common_end,reverse_stop]

/-- The Wilson carrier of the closed exchange is the ordered
difference of the two legs with their common endpoints. -/
theorem wilson_word_exchange_holonomy (U : CoverConfig SUtwo) (b : Cover) (u v : List Axis) :
    travel U b (exchangedReturnWalk u v) =
      travel U b (positiveWalk (u++v)) * (travel U b (positiveWalk (v++u)))⁻¹ := by
  unfold exchangedReturnWalk
  rw [travel_append,exchanged_return_common_end,travel_reverse]

/-- Refinement keeps the same exchange of source and return segment
at every depth, with their actual occurrence order. -/
theorem substitution_word_exchange_refines (σ : PisotSpec.Subst 4) (k : ℕ) (u v : List Axis) :
    refineReturnWalk (substitutionReturnPath σ k) (exchangedReturnWalk u v) =
      exchangedReturnWalk (u.flatMap (σ.iter k)) (v.flatMap (σ.iter k)) := by
  have expand (w : List Axis) :
      refineReturnWalk (substitutionReturnPath σ k) (positiveWalk w) =
        positiveWalk (w.flatMap (σ.iter k)) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change substitutionReturnPath σ k a ++
        refineReturnWalk (substitutionReturnPath σ k) (positiveWalk w) = _
      rw [ih,List.flatMap_cons]
      exact List.map_append.symm
  unfold exchangedReturnWalk
  rw [refine_return_append,refine_return_reverse,expand,expand,List.flatMap_append,List.flatMap_append]




open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The two cuts in the Pisot contradiction are literally cuts of the
ordered Wilson exchange. Moving the return segment to the front moves
the second marked occurrence by the original signed return displacement. -/
theorem pisot_wilson_exchange_marked_cuts (W : List Axis) (b : Cover)
    (i j r s : ℕ) (hrs : r ≤ s) (hi : i ≤ W.length) :
    let y := (W.take s).drop r
    let delta := cut W s - cut W r
    ((W++y).take i = W.take i) ∧
    ((y++W).take (y.length+j) = y++W.take j) ∧
    stop b (positiveWalk ((W++y).take i)) = b + cut W i ∧
    stop b (positiveWalk ((y++W).take (y.length+j))) = (b+delta) + cut W j ∧
    ∀ U : CoverConfig SUtwo,
      travel U b (positiveWalk ((y++W).take (y.length+j))) =
        travel U b (positiveWalk y) * travel U (b+delta) (positiveWalk (W.take j)) := by
  dsimp only
  let y := (W.take s).drop r
  let delta := cut W s - cut W r
  have segment : W.take s = W.take r ++ y := by
    dsimp [y]
    conv_lhs => rw [← List.take_append_drop r (W.take s)]
    rw [List.take_take, min_eq_left hrs]
  have dy : ab y = delta := by
    change _ = ab (W.take s) - ab (W.take r)
    rw [segment, ab_append]
    abel
  have left : (W++y).take i = W.take i := List.take_append_of_le_length hi
  have right : (y++W).take (y.length+j) = y++W.take j := by
    rw [List.take_append, List.take_of_length_le (by omega : y.length ≤ y.length+j),
      show y.length+j-y.length = j by omega]
  have endpoint (x : Cover) (w : List Axis) : stop x (positiveWalk w) = x + ab w := by
    funext a
    exact positive_cover_stop_count x w a
  refine ⟨left,right,?_,?_,?_⟩
  · rw [left,endpoint]
    rfl
  · rw [right,endpoint,ab_append,dy]
    exact (add_assoc _ _ _).symm
  · intro U
    rw [right,show positiveWalk (y++W.take j) = positiveWalk y++positiveWalk (W.take j) by
      simp [positiveWalk,List.map_append],travel_append,endpoint,dy]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Refinement preserves the cut at its actual occurrence index, which
is the length of the inflated prefix. The signed site displacement is
the incidence action on the original cut, including for nonunits. -/
theorem pisot_wilson_refined_marked_cut (sigma : PisotSpec.Subst 4)
    (m : ℕ) (W : List Axis) (i : ℕ) (b : Cover) :
    let V := W.flatMap (sigma.iter m)
    let I := ((W.take i).flatMap (sigma.iter m)).length
    V.take I = (W.take i).flatMap (sigma.iter m) ∧
    stop ((sigma.mat^m).mulVec b) (positiveWalk (V.take I)) =
      (sigma.mat^m).mulVec (b+cut W i) := by
  dsimp only
  have split : W.flatMap (sigma.iter m) = (W.take i).flatMap (sigma.iter m) ++
      (W.drop i).flatMap (sigma.iter m) := by
    rw [← List.flatMap_append,List.take_append_drop]
  have h : (W.flatMap (sigma.iter m)).take ((W.take i).flatMap (sigma.iter m)).length =
      (W.take i).flatMap (sigma.iter m) := by
    rw [split,List.take_append_of_le_length le_rfl,List.take_length]
  refine ⟨h,?_⟩
  rw [h]
  have endpoint : stop ((sigma.mat^m).mulVec b) (positiveWalk ((W.take i).flatMap (sigma.iter m))) =
      (sigma.mat^m).mulVec b + ab ((W.take i).flatMap (sigma.iter m)) := by
    funext a
    exact positive_cover_stop_count _ _ a
  rw [endpoint,ab_flatMap_iter,Matrix.mulVec_add]
  rfl

/-- In the smallest ordered closure the return discrepancy is exactly
the native plaquette holonomy. Equality of the endpoints cancels the
signed Pisot boundary while retaining this Wilson observable. -/
theorem exchanged_singleton_return_is_square (i j : Axis) :
    exchangedReturnWalk [i] [j] = square i j := rfl

/-- Exact annihilation of all common-source exchange reads would force
each plaquette on the cover to be flat. Thus the closed boundary alone
cannot be used as an exact Wilson annihilator. -/
theorem flat_faces_of_all_exchanged_returns_identity (U : CoverConfig SUtwo)
    (h : ∀ (b : Cover) (u v : List Axis), travel U b (exchangedReturnWalk u v) = 1) :
    ∀ p : Face ℤ, faceValue U p = 1 := by
  intro p
  have h' := h p.1 [p.2.val.1] [p.2.val.2]
  rw [exchanged_singleton_return_is_square] at h'
  exact h'



noncomputable section

variable {n : Side}

open scoped Quaternion in
private theorem lift_identity : (Orient.lift (1 : SUtwo.El) : ℍ[ℝ]) = 1 := by
  let L := (Orient.lift (1 : SUtwo.El) : ℍ[ℝ])
  have nz : L ≠ 0 := norm_ne_zero_iff.mp (by rw [Orient.lift_norm]; norm_num)
  have h := Orient.lift_mul (1 : SUtwo.El) 1
  rw [mul_one] at h
  exact mul_left_cancel₀ nz (h.symm.trans (mul_one L).symm)

open scoped Quaternion in
/-- Exponential of an imaginary generator in the actual SU(2)
link group, using the existing sphere-to-Wilson chart. -/
def imaginaryWilsonLink (q : ℍ[ℝ]) (hq : q.re = 0) : SUtwo.El :=
  Bridge.Φ ⟨NormedSpace.exp q,by
    rw [Metric.mem_sphere,dist_zero_right,Quaternion.norm_exp,hq,NormedSpace.exp_zero,norm_one]⟩

open scoped Quaternion in
private theorem lift_imaginaryWilsonLink (q : ℍ[ℝ]) (hq : q.re = 0) :
    (Orient.lift (imaginaryWilsonLink q hq) : ℍ[ℝ]) = NormedSpace.exp q := by
  unfold imaginaryWilsonLink
  rw [Orient.lift_Φ]

open scoped Quaternion in
private theorem imaginaryWilsonLink_chord_le (q : ℍ[ℝ]) (hq : q.re = 0) :
    returnChord (imaginaryWilsonLink q hq) 1 ≤ ‖q‖ := by
  have hu : ‖NormedSpace.exp q‖ = 1 := by
    rw [Quaternion.norm_exp,hq,NormedSpace.exp_zero,norm_one]
  have hre : (NormedSpace.exp q).re = Real.cos ‖q‖ := by
    simp [Quaternion.re_exp,hq,NormedSpace.exp_zero]
  unfold returnChord
  rw [lift_imaginaryWilsonLink,lift_identity]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,hu,norm_one]
  have h : inner ℝ (NormedSpace.exp q : ℍ[ℝ]) (1 : ℍ[ℝ]) = Real.cos ‖q‖ := by
    rw [← hre,Quaternion.inner_def]
    simp
  rw [h]
  linarith only [Real.one_sub_sq_div_two_le_cos (x := ‖q‖)]

open scoped Quaternion in
private theorem lift_wilson_pow (u : SUtwo.El) (m : ℕ) :
    (Orient.lift (u^m) : ℍ[ℝ]) = (Orient.lift u : ℍ[ℝ])^m := by
  induction m with
  | zero => simp [lift_identity]
  | succ m ih => rw [pow_succ,pow_succ,Orient.lift_mul,ih]

open scoped Quaternion in
private theorem imaginaryWilsonLink_div_pow (q : ℍ[ℝ]) (hq : q.re = 0) (m : ℕ) (hm : m ≠ 0) :
    imaginaryWilsonLink ((m:ℝ)⁻¹ • q) (by simp [hq])^m = imaginaryWilsonLink q hq := by
  apply_fun Orient.lift
  · apply Subtype.ext
    let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
    rw [lift_wilson_pow,lift_imaginaryWilsonLink,lift_imaginaryWilsonLink,← NormedSpace.exp_nsmul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hm),one_smul]
  · intro x y h
    simpa only [Orient.Φ_lift] using congrArg Bridge.Φ h

private theorem constant_direction_travel (g : Axis → SUtwo.El)
    (x : Site n) (i : Axis) (m : ℕ) :
    travel ((fun e => g e.2) : Config SUtwo n) x (List.replicate m (posDir i)) = (g i)^m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ]
      simp only [travel,Step.pos_read,ih,pow_succ']

open scoped Quaternion in
private theorem constant_square_price_le (g : Axis → SUtwo.El)
    (p : Face (Per n)) :
    SUtwo.price (faceValue ((fun e => g e.2) : Config SUtwo n) p) ≤
      2*(returnChord (g p.2.val.1) 1)^2*(returnChord (g p.2.val.2) 1)^2 := by
  let u := g p.2.val.1
  let v := g p.2.val.2
  have face : faceValue ((fun e => g e.2) : Config SUtwo n) p = u*v*u⁻¹*v⁻¹ := by
    simp [faceValue,Slice.square_val,u,v]
  have e : returnChord (u*v*u⁻¹*v⁻¹) 1 = returnChord (u*v) (v*u) := by
    rw [show u*v*u⁻¹*v⁻¹ = (u*v)*(v*u)⁻¹ by group,
      ← show (v*u)*(v*u)⁻¹ = 1 by simp]
    exact returnChord_right _ _ _
  let U := (Orient.lift u : ℍ[ℝ])
  let V := (Orient.lift v : ℍ[ℝ])
  have eq : U*V-V*U = (U-1)*(V-1)-(V-1)*(U-1) := by noncomm_ring
  have a : returnChord (u*v) (v*u) ≤ 2*returnChord u 1*returnChord v 1 := by
    unfold returnChord
    rw [Orient.lift_mul,Orient.lift_mul,lift_identity]
    change ‖U*V-V*U‖ ≤ 2*‖U-1‖*‖V-1‖
    rw [eq]
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [norm_mul]
    ring
  have sq := pow_le_pow_left₀ (show 0 ≤ returnChord (u*v) (v*u) from norm_nonneg _) a 2
  rw [← e,return_chord_identity_sq,mul_pow,mul_pow] at sq
  rw [face]
  change SUtwo.price (u*v*u⁻¹*v⁻¹) ≤ 2*(returnChord u 1)^2*(returnChord v 1)^2
  linarith only [sq]

open scoped Quaternion in
set_option maxHeartbeats 950000 in
/-- Coherent fine curvature can survive exact Wilson blocking.
Each fine plaquette has price of order the inverse fourth power of
the refinement factor, while the full coarse return field is
exactly prescribed by the unscaled generators. -/
theorem cubic_small_plaquettes_can_retain_parent_returns {c f : Side} (g : Ratio c f)
    (A : Axis → ℍ[ℝ]) (imaginary : ∀ i, (A i).re = 0) :
    ∃ U : Config SUtwo f,
      (∀ e, cubicReturnField g U e = imaginaryWilsonLink (A e.2) (imaginary e.2)) ∧
      ∀ p : Face (Per f), (g.count.val:ℝ)^4 * SUtwo.price (faceValue U p) ≤
        2*‖A p.2.val.1‖^2*‖A p.2.val.2‖^2 := by
  let m := g.count.val
  have mp : 0 < m := g.count.pos
  have mR : 0 < (m:ℝ) := by exact_mod_cast mp
  let fine := fun i => imaginaryWilsonLink ((m:ℝ)⁻¹ • A i)
    (by simp [imaginary])
  let U : Config SUtwo f := fun e => fine e.2
  refine ⟨U,?_,?_⟩
  · intro e
    change travel (fun z => fine z.2) (g.embed e.1) (List.replicate m (posDir e.2)) = _
    rw [constant_direction_travel]
    exact imaginaryWilsonLink_div_pow _ _ _ mp.ne'
  · intro p
    have chord (i : Axis) : returnChord (fine i) 1 ≤ ‖A i‖/(m:ℝ) := by
      have h := imaginaryWilsonLink_chord_le ((m:ℝ)⁻¹ • A i) (by simp [imaginary])
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr mR.le)] at h
      simpa only [div_eq_mul_inv,mul_comm] using h
    let i := p.2.val.1
    let j := p.2.val.2
    have h := constant_square_price_le fine p
    have hi := pow_le_pow_left₀ (show 0 ≤ returnChord (fine i) 1 from norm_nonneg _) (chord i) 2
    have hj := pow_le_pow_left₀ (show 0 ≤ returnChord (fine j) 1 from norm_nonneg _) (chord j) 2
    have big : SUtwo.price (faceValue U p) ≤
        2*(‖A i‖/(m:ℝ))^2*(‖A j‖/(m:ℝ))^2 :=
      h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num)) hj
        (sq_nonneg _) (by positivity))
    change (m:ℝ)^4*SUtwo.price (faceValue U p) ≤ 2*‖A i‖^2*‖A j‖^2
    refine (mul_le_mul_of_nonneg_left big (by positivity)).trans_eq ?_
    field_simp [mR.ne']


open scoped Quaternion in
def quaternionPrefixProduct (u : ℕ → ℍ[ℝ]) : ℕ → ℍ[ℝ]
  | 0 => 1
  | j+1 => quaternionPrefixProduct u j * u j

open scoped Quaternion in
set_option maxHeartbeats 1000000 in
/-- Ordered unit products can be compared using the signed prefix
sums rather than the sum of the unsigned link differences. The
additional term is the amount by which the two product frames
move while the prefix discrepancy is carried. -/
theorem ordered_unit_products_le_signed_prefix
    (u v : ℕ → ℍ[ℝ]) (N : ℕ)
    (unitU : ∀ j < N, ‖u j‖ = 1) (unitV : ∀ j < N, ‖v j‖ = 1)
    {B : ℝ} (prefixBound : ∀ k ≤ N, ‖∑ j ∈ Finset.range k,(u j-v j)‖ ≤ B) :
    ‖quaternionPrefixProduct u N-quaternionPrefixProduct v N‖ ≤
      ‖∑ j ∈ Finset.range N,(u j-v j)‖ +
        B*(∑ j ∈ Finset.range N,(‖u j-1‖+‖v j-1‖)) := by
  let P := quaternionPrefixProduct u
  let Q := quaternionPrefixProduct v
  let D := fun j => ∑ i ∈ Finset.range j,(u i-v i)
  let F := fun j => P j-Q j-P j*D j
  let cost := fun j => ‖u j-1‖+‖v j-1‖
  have pn (k) (hk : k ≤ N) : ‖P k‖ = 1 := by
    induction k with
    | zero => exact norm_one
    | succ j ih =>
        change ‖P j*u j‖ = 1
        rw [norm_mul,ih (by omega),unitU j (by omega),mul_one]
  have step (j) :
      F (j+1) = F j*v j+P j*(D j*(v j-1)+(1-u j)*D (j+1)) := by
    dsimp [F]
    change (P j*u j-Q j*v j)-(P j*u j)*D (j+1) = _
    have e : D (j+1)=D j+(u j-v j) := Finset.sum_range_succ ..
    rw [e]
    noncomm_ring
  have cap (k) (hk : k ≤ N) : ‖F k‖ ≤ B*∑ j ∈ Finset.range k,cost j := by
    induction k with
    | zero => simp [F,P,Q,D,quaternionPrefixProduct]
    | succ j ih =>
        have hj : j < N := by omega
        have p := pn j (by omega)
        have d := prefixBound j (by omega)
        have e := prefixBound (j+1) hk
        change ‖D j‖ ≤ B at d
        change ‖D (j+1)‖ ≤ B at e
        rw [Finset.sum_range_succ, show B*((∑ i ∈ Finset.range j,cost i)+cost j) =
          B*(∑ i ∈ Finset.range j,cost i)+B*cost j by ring, step]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul,norm_mul,p,one_mul,unitV j hj,mul_one]
        refine add_le_add (ih (by omega)) ((norm_add_le _ _).trans ?_)
        rw [norm_mul,norm_mul,norm_sub_rev (1 : ℍ[ℝ]) (u j)]
        have h₁ := mul_le_mul_of_nonneg_right d (norm_nonneg (v j-1))
        have h₂ := mul_le_mul_of_nonneg_left e (norm_nonneg (u j-1))
        change _ ≤ B*(‖u j-1‖+‖v j-1‖)
        nlinarith only [h₁,h₂]
  have split : P N-Q N = P N*D N+F N := by unfold F; abel
  change ‖P N-Q N‖ ≤ _
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,pn N le_rfl,one_mul]
  exact add_le_add le_rfl (cap N le_rfl)


open PisotSpec PisotSpec.Subst PisotSpec.OrderedResidueSupport
  PisotSpec.LevelBalance PisotSpec.ExposedPairExclusion PisotSpec.DigitOccupancy in
open scoped Quaternion in
private theorem cover_axis_word_lift (g : Axis → SUtwo.El) (x : Cover) (w : List Axis) :
    (Orient.lift (travel ((fun e => g e.2) : CoverConfig SUtwo) x (positiveWalk w)) : ℍ[ℝ]) =
      (w.map (fun a => (Orient.lift (g a) : ℍ[ℝ]))).prod := by
  induction w generalizing x with
  | nil => exact lift_identity
  | cons a w ih =>
    simp only [positiveWalk, List.map_cons, travel, Step.pos_read, Orient.lift_mul, List.prod_cons]
    exact congrArg (fun y : ℍ[ℝ] => (Orient.lift (g a) : ℍ[ℝ])*y) (ih _)

open scoped Quaternion in
private theorem getD_product_take (w : List Axis) (g : Axis → ℍ[ℝ]) (j : ℕ)
    (hj : j ≤ w.length) :
    quaternionPrefixProduct (fun k => g (w.getD k 0)) j = ((w.take j).map g).prod := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < w.length := by omega
    have step : w.take (j+1) = w.take j ++ [w[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem lt]
      rfl
    rw [quaternionPrefixProduct, ih (by omega), step]
    simp only [List.getD, List.getElem?_eq_getElem lt, Option.getD_some,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one]

open scoped Quaternion in
private theorem getD_sum_take (w : List Axis) (g : Axis → ℍ[ℝ]) (j : ℕ)
    (hj : j ≤ w.length) :
    ∑ k ∈ Finset.range j, g (w.getD k 0) = ((w.take j).map g).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    have lt : j < w.length := by omega
    have step : w.take (j+1) = w.take j ++ [w[j]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem lt]
      rfl
    rw [Finset.sum_range_succ, ih (by omega), step]
    simp only [List.getD, List.getElem?_eq_getElem lt, Option.getD_some,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

open scoped Quaternion in
private theorem sum_ab_smul (w : List Axis) (g : Axis → ℍ[ℝ]) :
    (w.map g).sum = ∑ a, (PisotSpec.Subst.ab w a : ℝ) • g a := by
  classical
  induction w with
  | nil => simp [PisotSpec.Subst.ab_nil]
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons, ih, PisotSpec.Subst.ab_cons, Pi.add_apply,
      Int.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp

open PisotSpec.OrderedResidueSupport in
/-- The oriented edge of a word at a given occurrence index. -/
def exchangeOccurrence (b : Cover) (w : List Axis) (i : ℕ) :
    PisotSpec.ResetBranching.Tile 4 := (w.getD i 0,b+cut w i)

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains
  PisotSpec.LevelBalance PisotSpec.NoRealTrap PisotSpec.UnmatchedDecay in
theorem exchange_unmatched_count_le_signed_tiles (b : Cover) (w z : List Axis)
    (same : w.length = z.length) :
    (((Finset.range w.length).filter fun i => exchangeOccurrence b w i ≠
      exchangeOccurrence b z i).card : ℝ) ≤ nrm (chain w b - chain z b) := by
  classical
  let edge := exchangeOccurrence b
  have index (v v' : List Axis) (i j : ℕ) (hi : i ≤ v.length) (hj : j ≤ v'.length)
      (eq : edge v i = edge v' j) : i = j := by
    have eq' : cut v i = cut v' j := add_left_cancel (congrArg Prod.snd eq)
    have a := total_cut v i hi
    have c := total_cut v' j hj
    rw [eq',c] at a
    exact_mod_cast a.symm
  let M := (Finset.range w.length).filter fun i => edge w i ≠ edge z i
  let G := M.image (edge w)
  have card : G.card = M.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    exact index w w i j
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).le
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1).le e
  have count : (M.card : ℝ) ≤ nrm (chain w b - chain z b) := by
    rw [← card]
    apply card_le_nrm
    intro A ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    have hwi : i < w.length := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hzi : i < z.length := same ▸ hwi
    have unequal := (Finset.mem_filter.mp hi).2
    have edgeEq (v : List Axis) (j : Fin v.length) :
        (v[j],b+cut v j) = edge v j := by
      simp [edge,exchangeOccurrence,List.getD]
    rw [co_sub,chain_sum,chain_sum,co_sum,co_sum]
    simp only [co_tl, edgeEq]
    have one : (1:ℝ) ≤ ∑ j : Fin w.length, if edge w j = edge w i then 1 else 0 := by
      have h := Finset.single_le_sum
        (f := fun j : Fin w.length => if edge w j = edge w i then (1:ℝ) else 0)
        (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ ⟨i,hwi⟩)
      simpa using h
    have zero : (∑ j : Fin z.length, if edge z j = edge w i then (1:ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg]
      intro eq
      have e : j.val = i := index z w j i j.isLt.le hwi.le eq
      rw [e] at eq
      exact unequal eq.symm
    rw [zero,sub_zero]
    exact one
  exact count

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains
  PisotSpec.LevelBalance PisotSpec.NoRealTrap PisotSpec.UnmatchedDecay in
/-- In a positive path an oriented edge determines its step index via
the sum of its site coordinates. Consequently exact shared tiles cancel
as exact link reads, even in a spatially varying Wilson field. -/
theorem wilson_ordered_read_le_signed_tile_count (U : CoverConfig SUtwo) (b : Cover)
    (w z : List Axis) (same : w.length = z.length) (ε : ℝ) (ε0 : 0 ≤ ε)
    (small : ∀ e, returnChord (U e) 1 ≤ ε) :
    returnChord (travel U b (positiveWalk w)) (travel U b (positiveWalk z)) ≤
      (2*ε)*nrm (chain w b - chain z b) := by
  classical
  let edge := exchangeOccurrence b
  have pos (v : List Axis) (i : ℕ) :
      stop b (positiveWalk (v.take i)) = b+cut v i := by
    funext a
    exact positive_cover_stop_count _ _ a
  let M := (Finset.range w.length).filter fun i => edge w i ≠ edge z i
  have count : (M.card : ℝ) ≤ nrm (chain w b - chain z b) :=
    exchange_unmatched_count_le_signed_tiles b w z same
  let P (v : List Axis) (i : ℕ) := travel U b (positiveWalk (v.take i))
  have step (v : List Axis) (i : ℕ) (hi : i < v.length) :
      P v (i+1) = P v i * U ((edge v i).2, (edge v i).1) := by
    have take : v.take (i+1) = v.take i ++ [v[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      rfl
    dsimp [P]
    rw [take, show positiveWalk (v.take i ++ [v[i]]) =
      positiveWalk (v.take i) ++ [posDir v[i]] by exact List.map_append,
      travel_append,pos]
    simp [travel,Step.pos_read,edge,exchangeOccurrence,List.getD,List.getElem?_eq_getElem hi]
  have budget (k) (hk : k ≤ w.length) :
      returnChord (P w k) (P z k) ≤ (2*ε)*
        (((Finset.range k).filter fun i => edge w i ≠ edge z i).card : ℝ) := by
    induction k with
    | zero => simp [P,positiveWalk,travel,returnChord]
    | succ k ih =>
      have hw : k < w.length := by omega
      have hz : k < z.length := same ▸ hw
      let X := U ((edge w k).2, (edge w k).1)
      let Y := U ((edge z k).2, (edge z k).1)
      rw [step w k hw,step z k hz]
      change returnChord (P w k*X) (P z k*Y) ≤ _
      rw [Finset.range_add_one]
      by_cases eq : edge w k = edge z k
      · have e : X = Y := by simp [X,Y,eq]
        rw [e,returnChord_right,Finset.filter_insert,if_neg (not_not.mpr eq)]
        exact ih (by omega)
      · have pay : returnChord X Y ≤ 2*ε := by
          refine (returnChord_triangle X 1 Y).trans ?_
          rw [returnChord_symm 1 Y]
          linarith [small ((edge w k).2,(edge w k).1), small ((edge z k).2,(edge z k).1)]
        refine (returnChord_triangle _ (P z k*X) _).trans ?_
        rw [returnChord_right,returnChord_left,Finset.filter_insert,if_pos eq,
          Finset.card_insert_of_notMem (by simp),Nat.cast_succ]
        linarith [ih (by omega)]
  have h := budget w.length le_rfl
  change returnChord (travel U b (positiveWalk (w.take w.length)))
    (travel U b (positiveWalk (z.take w.length))) ≤ (2*ε)*(M.card : ℝ) at h
  rw [List.take_length,List.take_of_length_le (by omega : z.length ≤ w.length)] at h
  exact h.trans (mul_le_mul_of_nonneg_left count (by positivity))

theorem cover_signed_stop (b : Cover) (w : Walk) (d : Axis) :
    stop b w d = b d + signedAxisDisplacement w d := by
  induction w generalizing b with
  | nil => simp [stop,signedAxisDisplacement]
  | cons u w ih =>
    simp only [stop,ih,Pi.add_apply,signedAxisDisplacement]
    rcases u with ⟨i,neg|neg⟩ <;> by_cases hi : d = i
    all_goals
      simp [hi,eq_comm,Step.vec,step_apply,posDir,negDir] <;> ring

private def coverCoordinateWalk (d : Axis) (z : ℤ) : Walk :=
  List.replicate z.toNat (posDir d) ++ List.replicate (-z).toNat (negDir d)

private def coverConnector (x y : Cover) : Walk :=
  coverCoordinateWalk 0 (y 0-x 0) ++ coverCoordinateWalk 1 (y 1-x 1) ++
  coverCoordinateWalk 2 (y 2-x 2) ++ coverCoordinateWalk 3 (y 3-x 3)

private theorem signed_displacement_append (P Q : Walk) (d : Axis) :
    signedAxisDisplacement (P++Q) d = signedAxisDisplacement P d + signedAxisDisplacement Q d := by
  simp [signedAxisDisplacement,List.count_append]
  ring

private theorem coordinate_walk_displacement (a d : Axis) (z : ℤ) :
    signedAxisDisplacement (coverCoordinateWalk a z) d = if a = d then z else 0 := by
  by_cases h : a = d
  · subst d
    simp only [coverCoordinateWalk,signedAxisDisplacement,List.count_append,List.count_replicate,
      posDir,negDir,Step.mk.injEq,beq_iff_eq,true_and, Bool.false_eq_true, Bool.true_eq_false,
      if_true,if_false,add_zero,zero_add]
    omega
  · simp [coverCoordinateWalk,signedAxisDisplacement,List.count_replicate,posDir,negDir,h]

private theorem cover_connector_end (x y : Cover) : stop x (coverConnector x y) = y := by
  funext d
  rw [cover_signed_stop]
  fin_cases d <;> simp [coverConnector,signed_displacement_append,coordinate_walk_displacement]

private theorem cover_connector_self (x : Cover) : coverConnector x x = [] := by
  simp [coverConnector,coverCoordinateWalk]

private theorem coordinate_walk_length_le (d : Axis) (z : ℤ) (B : ℕ)
    (h : |z| ≤ (B : ℤ)) : (coverCoordinateWalk d z).length ≤ B := by
  simp only [coverCoordinateWalk,List.length_append,List.length_replicate]
  have hu := (abs_le.mp h).2
  have hl := (abs_le.mp h).1
  omega

private theorem cover_connector_length_le (x y : Cover) (B : ℕ)
    (h : ∀ a, |y a-x a| ≤ (B : ℤ)) : (coverConnector x y).length ≤ 4*B := by
  simp only [coverConnector,List.length_append]
  have h0 := coordinate_walk_length_le 0 (y 0-x 0) B (h 0)
  have h1 := coordinate_walk_length_le 1 (y 1-x 1) B (h 1)
  have h2 := coordinate_walk_length_le 2 (y 2-x 2) B (h 2)
  have h3 := coordinate_walk_length_le 3 (y 3-x 3) B (h 3)
  omega

private theorem cover_return_coboundary (U : CoverConfig SUtwo)
    (x y : Cover) (a b : Step) (p q : Walk)
    (hp : stop x p = y) (hq : stop (x+a.vec) q = y+b.vec) :
    returnChord (travel U x ([a]++q)) (travel U x (p++[b])) =
      returnChord (travel U x (([a]++q)++reverse (p++[b]))) 1 := by
  have ends : stop x ([a]++q) = stop x (p++[b]) := by
    rw [stop_append,stop_append,hp]
    exact hq
  rw [travel_append (a := [a]++q),ends,travel_reverse]
  let Z := travel U x (p++[b])
  rw [show (1 : SUtwo.El) = Z*Z⁻¹ by group,returnChord_right]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem exchange_cut_step (b : Cover) (w : List Axis) (i : ℕ) (hi : i < w.length) :
    b + cut w (i+1) = (b + cut w i) + step (w.getD i 0) := by
  rw [PisotSpec.LevelBalance.cut_succ w i hi,add_assoc]
  congr 1
  funext a
  simp [step_apply,Pi.single_apply,List.getD,List.getElem?_eq_getElem hi]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem wilson_exchange_strip_cell_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ))
    (i : ℕ) (hi : i < w.length) :
    let x (j : ℕ) := b + cut w j
    let y (j : ℕ) := b + cut z j
    let p (j : ℕ) := coverConnector (x j) (y j)
    let a := posDir (w.getD i 0)
    let d := posDir (z.getD i 0)
    ∃ L : List (Cover × Step × Step),
      L.length ≤ (if exchangeOccurrence b w i ≠ exchangeOccurrence b z i then (8*B+2)^2 else 0) ∧
      ∀ U : CoverConfig SUtwo,
        returnChord (travel U (x i) ([a]++p (i+1))) (travel U (x i) (p i++[d])) ≤
          (L.map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  classical
  intro x y p a d
  let E (i : ℕ) := exchangeOccurrence b w i ≠ exchangeOccurrence b z i
  let C := (8*B+2)^2
  change ∃ L : List (Cover × Step × Step), L.length ≤ (if E i then C else 0) ∧ _
  have xstep : x (i+1) = x i+a.vec := exchange_cut_step b w i hi
  have ystep : y (i+1) = y i+d.vec := exchange_cut_step b z i (same ▸ hi)
  by_cases e : E i
  · let f := ([a]++p (i+1))++reverse (p i++[d])
    have zero : ∀ axis, signedAxisDisplacement f axis = 0 := by
      have hp : stop (x i) (p i) = y i := cover_connector_end _ _
      have hq : stop (x i+a.vec) (p (i+1)) = y i+d.vec := by
        rw [← xstep,← ystep]
        exact cover_connector_end _ _
      have ends : stop (x i) ([a]++p (i+1)) = stop (x i) (p i++[d]) := by
        rw [stop_append,stop_append,hp]
        exact hq
      have done : stop (x i) f = x i := by
        change stop (x i) (([a]++p (i+1))++reverse (p i++[d])) = x i
        rw [stop_append,ends,reverse_stop]
      intro axis
      have eq := congrFun done axis
      rw [cover_signed_stop] at eq
      omega
    obtain ⟨cells,len,estimate⟩ := signed_return_filling_budget (R := ℤ) f
    have cap (j : ℕ) (hj : j ≤ w.length) : (p j).length ≤ 4*B := by
      apply cover_connector_length_le
      intro axis
      change |b axis+cut z j axis-(b axis+cut w j axis)| ≤ _
      simpa only [add_sub_add_left_eq_sub] using width j hj axis
    have lenF : f.length ≤ 8*B+2 := by
      have h₁ := cap i hi.le
      have h₂ := cap (i+1) hi
      simp only [f,List.length_append,reverse,List.length_map,List.length_reverse,
        List.length_cons,List.length_nil]
      omega
    refine ⟨cells.map (fun c => (stop (x i) c.1,c.2)),?_,?_⟩
    · simpa only [if_pos e,List.length_map,C] using len.trans (Nat.pow_le_pow_left lenF 2)
    · intro U
      have h := estimate U (x i)
      rw [signed_return_normal_word_empty_of_zero_displacement f zero] at h
      simp only [travel,List.map_map] at h ⊢
      rw [cover_return_coboundary U _ (y i) _ _ _ _ (cover_connector_end _ _)
        (by rw [← xstep,← ystep]; exact cover_connector_end _ _)]
      exact h
  · have eq : exchangeOccurrence b w i = exchangeOccurrence b z i := not_not.mp e
    have sameSite : x i = y i := congrArg Prod.snd eq
    have sameDir : a = d := congrArg (posDir ∘ Prod.fst) eq
    have next : x (i+1) = y (i+1) := by rw [xstep,ystep,sameDir,sameSite]
    have p0 : p i = [] := by dsimp [p]; rw [sameSite,cover_connector_self]
    have p1 : p (i+1) = [] := by dsimp [p]; rw [next,cover_connector_self]
    refine ⟨[],by simp [e],?_⟩
    intro U
    rw [p0,p1,sameDir]
    simp [returnChord]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
/-- Fill the two ordered paths cell by cell, joining corresponding cuts by
short connectors. Every matched occurrence contributes an empty list.
The budget is the signed Pisot tile count times the square of the maximal
length of one connector loop. The receipts do not depend on the field. -/
theorem wilson_exchange_strip_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (terminal : ab w = ab z) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ)) :
    ∃ cells : List (Cover × Step × Step),
      (cells.length : ℝ) ≤ ((8*B+2 : ℕ) : ℝ)^2 * nrm (chain w b - chain z b) ∧
      ∀ U : CoverConfig SUtwo,
        returnChord (travel U b (positiveWalk w)) (travel U b (positiveWalk z)) ≤
          (cells.map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  classical
  let x (i : ℕ) := b + cut w i
  let y (i : ℕ) := b + cut z i
  let p (i : ℕ) := coverConnector (x i) (y i)
  let a (i : ℕ) := posDir (w.getD i 0)
  let d (i : ℕ) := posDir (z.getD i 0)
  let E (i : ℕ) := exchangeOccurrence b w i ≠ exchangeOccurrence b z i
  let C := (8*B+2)^2
  have xsite (i) : stop b (positiveWalk (w.take i)) = x i := by
    funext e
    exact positive_cover_stop_count b _ e
  have ysite (i) : stop b (positiveWalk (z.take i)) = y i := by
    funext e
    exact positive_cover_stop_count b _ e
  have takeStep (W : List Axis) (i : ℕ) (hi : i < W.length) :
      positiveWalk (W.take (i+1)) = positiveWalk (W.take i) ++ [posDir (W.getD i 0)] := by
    have take : W.take (i+1) = W.take i ++ [W[i]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem hi]
      rfl
    rw [take]
    simpa only [positiveWalk,List.map_cons,List.map_nil,List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using
      (List.map_append (f := posDir) (l₁ := W.take i) (l₂ := [W[i]]))
  have localReceipts (i : ℕ) (hi : i < w.length) :=
    wilson_exchange_strip_cell_receipts b w z same B width i hi
  let P (U : CoverConfig SUtwo) (i : ℕ) := travel U b (positiveWalk (w.take i))
  let Q (U : CoverConfig SUtwo) (i : ℕ) := travel U b (positiveWalk (z.take i))
  have pay (k : ℕ) (hk : k ≤ w.length) :
      ∃ L : List (Cover × Step × Step),
        L.length ≤ C*((Finset.range k).filter E).card ∧
        ∀ U : CoverConfig SUtwo,
          returnChord (P U k * travel U (x k) (p k)) (Q U k) ≤
            (L.map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
    induction k with
    | zero =>
      refine ⟨[],by simp,?_⟩
      have e : x 0 = y 0 := by simp [x,y,cut,ab_nil]
      have p0 : p 0 = [] := by dsimp [p]; rw [e,cover_connector_self]
      intro U
      simp [P,Q,positiveWalk,travel,p0,returnChord]
    | succ k ih =>
      have lt : k < w.length := hk
      obtain ⟨L,Llen,Lpay⟩ := ih lt.le
      obtain ⟨R,Rlen,Rpay⟩ := localReceipts k lt
      change R.length ≤ (if E k then C else 0) at Rlen
      refine ⟨L++R,?_ ,?_⟩
      · rw [Finset.range_add_one,Finset.filter_insert,List.length_append]
        by_cases e : E k
        · rw [if_pos e,Finset.card_insert_of_notMem (by simp),Nat.mul_succ]
          exact add_le_add Llen (by simpa only [if_pos e] using Rlen)
        · rw [if_neg e]
          have r0 : R.length = 0 := Nat.eq_zero_of_le_zero (by simpa only [if_neg e] using Rlen)
          simpa only [r0,add_zero] using Llen
      · intro U
        have Pstep : P U (k+1) = P U k*travel U (x k) [a k] := by
          dsimp [P]
          rw [takeStep w k lt,travel_append,xsite]
        have Qstep : Q U (k+1) = Q U k*travel U (y k) [d k] := by
          dsimp [Q]
          rw [takeStep z k (same ▸ lt),travel_append,ysite]
        have head : stop (x k) [a k] = x (k+1) := (exchange_cut_step b w k lt).symm
        have bridge : stop (x k) (p k) = y k := cover_connector_end _ _
        rw [Pstep,Qstep,mul_assoc,← head,← travel_append]
        refine (returnChord_triangle _ (P U k*travel U (x k) (p k++[d k])) _).trans ?_
        rw [returnChord_left,travel_append (a := p k),bridge,← mul_assoc,returnChord_right,
          List.map_append,List.sum_append]
        have r := Rpay U
        rw [travel_append (a := p k),bridge] at r
        exact (add_le_add r (Lpay U)).trans_eq (add_comm _ _)
  obtain ⟨cells,len,h⟩ := pay w.length le_rfl
  refine ⟨cells,?_ ,?_⟩
  · have l : (cells.length : ℝ) ≤ (C : ℝ)*(((Finset.range w.length).filter E).card : ℝ) := by
      exact_mod_cast len
    refine l.trans (le_trans (mul_le_mul_of_nonneg_left
      (exchange_unmatched_count_le_signed_tiles b w z same) (by positivity)) ?_)
    simp [C]
  · intro U
    have hz : z.take w.length = z := List.take_of_length_le (by omega)
    have ends : x w.length = y w.length := by
      simp only [x,y,cut,List.take_length,hz,terminal]
    have vanish : p w.length = [] := by dsimp [p]; rw [ends,cover_connector_self]
    simpa only [P,Q,List.take_length,hz,vanish,travel,mul_one] using h U

/-- The level of a vertex measured by the total coordinate increment
from the origin of the chart. -/
def coverStripLayer (b x : Cover) : ℕ :=
  (∑ a : Axis, (x-b) a).toNat

open PisotSpec.OrderedResidueSupport in
/-- The reference prefix and the connector to a cover vertex determine
one frame there, independently of which comparison route reaches it. -/
def wilsonStripFrame (U : CoverConfig SUtwo) (b : Cover) (w : List Axis) (x : Cover) : SUtwo.El :=
  let i := coverStripLayer b x
  let y := b+cut w i
  travel U b (positiveWalk (w.take i))*travel U y (coverConnector y x)

open PisotSpec.OrderedResidueSupport in
private theorem cover_strip_layer_at_cut (b : Cover) (w : List Axis) (i : ℕ)
    (hi : i ≤ w.length) : coverStripLayer b (b+cut w i) = i := by
  unfold coverStripLayer
  rw [add_sub_cancel_left]
  simpa using congrArg Int.toNat (PisotSpec.LevelBalance.total_cut w i hi)

open PisotSpec.OrderedResidueSupport in
private theorem strip_gauge_at_cut (U : CoverConfig SUtwo) (b : Cover)
    (w z : List Axis) (i : ℕ) (hi : i ≤ z.length) :
    wilsonStripFrame U b w (b+cut z i) = travel U b (positiveWalk (w.take i)) *
      travel U (b+cut w i) (coverConnector (b+cut w i) (b+cut z i)) := by
  unfold wilsonStripFrame
  rw [cover_strip_layer_at_cut b z i hi]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem strip_prefix_succ (U : CoverConfig SUtwo) (b : Cover)
    (w : List Axis) (i : ℕ) (hi : i < w.length) :
    travel U b (positiveWalk (w.take (i+1))) =
      travel U b (positiveWalk (w.take i)) * U (b+cut w i,w.getD i 0) := by
  have base : stop b (positiveWalk (w.take i)) = b+cut w i := by
    funext a
    exact positive_cover_stop_count b _ a
  rw [List.take_succ_eq_append_getElem hi]
  rw [show positiveWalk (w.take i ++ [w[i]]) = positiveWalk (w.take i) ++ [posDir w[i]]
    from List.map_append]
  rw [travel_append,base]
  simp [travel,List.getD,List.getElem?_eq_getElem hi]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
private theorem wilson_exchange_strip_canonical_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ)) :
    ∃ cells : Fin w.length → List (Cover × Step × Step),
      (∀ i, (cells i).length ≤
        if exchangeOccurrence b w i ≠ exchangeOccurrence b z i then (8*B+2)^2 else 0) ∧
      ((∑ i : Fin w.length,(cells i).length : ℕ) : ℝ) ≤
        ((8*B+2 : ℕ) : ℝ)^2 * nrm (chain w b - chain z b) ∧
      ∀ U : CoverConfig SUtwo, let q := wilsonStripFrame U b w
      ∀ i : Fin w.length,
        Lattice.gauge q U ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1) = 1 ∧
        returnChord (Lattice.gauge q U ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)) 1 ≤
          ((cells i).map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  classical
  choose cells len paid using fun i : Fin w.length =>
    wilson_exchange_strip_cell_receipts b w z same B width i.val i.isLt
  refine ⟨cells,len,?_,?_⟩
  · let E (i : ℕ) := exchangeOccurrence b w i ≠ exchangeOccurrence b z i
    let C := (8*B+2)^2
    have count : (∑ i : Fin w.length,(cells i).length) ≤
        C*((Finset.range w.length).filter E).card := by
      refine (Finset.sum_le_sum fun i _ => len i).trans_eq ?_
      change (∑ i : Fin w.length, if E i then C else 0) = _
      rw [Fin.sum_univ_eq_sum_range (fun i => if E i then C else 0) w.length,
        ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact congrArg (fun S : Finset ℕ => C*S.card) (Finset.ext (fun i => by simp))
    have cap : ((∑ i : Fin w.length,(cells i).length : ℕ) : ℝ) ≤
        (C:ℝ)*(((Finset.range w.length).filter E).card:ℝ) := by exact_mod_cast count
    have h := mul_le_mul_of_nonneg_left (exchange_unmatched_count_le_signed_tiles b w z same)
      (Nat.cast_nonneg C : (0:ℝ) ≤ C)
    simpa only [C,Nat.cast_pow] using cap.trans h
  · intro U
    let P (i : ℕ) := travel U b (positiveWalk (w.take i))
    let x (i : ℕ) := b+cut w i
    let y (i : ℕ) := b+cut z i
    let R (i : ℕ) := travel U (x i) (coverConnector (x i) (y i))
    intro q i
    have qx (j : ℕ) (hj : j ≤ w.length) : q (x j) = P j := by
      have h := strip_gauge_at_cut U b w w j hj
      change q (x j) = P j*travel U (x j) (coverConnector (x j) (x j)) at h
      rwa [cover_connector_self,travel,mul_one] at h
    have qy (j : ℕ) (hj : j ≤ w.length) : q (y j) = P j*R j :=
      strip_gauge_at_cut U b w z j (same ▸ hj)
    have xs : x (i.val+1) = x i + step (w.getD i 0) := exchange_cut_step b w i i.isLt
    have ys : y (i.val+1) = y i + step (z.getD i 0) := exchange_cut_step b z i (same ▸ i.isLt)
    have next : P (i.val+1) = P i * U (x i,w.getD i 0) := strip_prefix_succ U b w i i.isLt
    constructor
    · change q (x i) * U (x i,w.getD i 0) * (q (x i+step (w.getD i 0)))⁻¹ = 1
      rw [← xs,qx _ i.isLt.le,qx _ i.isLt,next,mul_inv_cancel]
    · let A := U (x i,w.getD i 0) * R (i.val+1)
      let D := R i * U (y i,z.getD i 0)
      have h := paid i U
      rw [travel_append,travel_append,cover_connector_end] at h
      simp only [travel,Step.pos_read,Step.vec_pos,mul_one,stop] at h
      rw [← xs] at h
      change returnChord A D ≤ _ at h
      change returnChord (q (y i)*U (y i,z.getD i 0)*(q (y i+step (z.getD i 0)))⁻¹) 1 ≤ _
      rw [← ys,qy _ i.isLt.le,qy _ i.isLt,next]
      have exchange : P i*R i*U (y i,z.getD i 0)*((P i*U (x i,w.getD i 0))*R (i.val+1))⁻¹ =
          P i*(D*A⁻¹)*(P i)⁻¹ := by dsimp [A,D]; group
      have value : returnChord (P i*(D*A⁻¹)*(P i)⁻¹) 1 = returnChord A D := by
        conv_lhs => rw [show (1 : SUtwo.El) = P i*(A*A⁻¹)*(P i)⁻¹ by group]
        rw [returnChord_right,returnChord_left,returnChord_right,returnChord_symm D A]
      rw [exchange,value]
      exact h

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
/-- Attach the strip receipts to the physical links of the second rail
in a single gauge on the integer cover. At contacts both rails use the
same vertex frame. The estimate therefore survives cutting or switching
rails at any of their actual intersections. -/
theorem wilson_exchange_strip_gauge_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ)) :
    ∃ cells : Fin w.length → List (Cover × Step × Step),
      ((∑ i : Fin w.length,(cells i).length : ℕ) : ℝ) ≤
        ((8*B+2 : ℕ) : ℝ)^2 * nrm (chain w b - chain z b) ∧
      ∀ U : CoverConfig SUtwo, ∃ q : Cover → SUtwo.El, ∀ i : Fin w.length,
        Lattice.gauge q U ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1) = 1 ∧
        returnChord (Lattice.gauge q U ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)) 1 ≤
          ((cells i).map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  obtain ⟨cells,_,cap,paid⟩ := wilson_exchange_strip_canonical_receipts b w z same B width
  exact ⟨cells,cap,fun U => ⟨wilsonStripFrame U b w,paid U⟩⟩

/-- Actual cover link addresses, including backwards reads and
repeated occurrences of the same physical link. -/
def coverReturnReadLinks (b : Cover) : Walk → List (Edge Cover)
  | [] => []
  | s::w => s.used b :: coverReturnReadLinks (b+s.vec) w

private theorem cover_return_chord_le_reads (U : CoverConfig SUtwo) (b : Cover) (w : Walk) :
    returnChord (travel U b w) 1 ≤
      ((coverReturnReadLinks b w).map fun e => returnChord (U e) 1).sum := by
  induction w generalizing b with
  | nil => simp [travel,coverReturnReadLinks,returnChord]
  | cons s w ih =>
    have head : returnChord (s.read U b) 1 = returnChord (U (s.used b)) 1 := by
      cases h : s.neg
      · simp [Step.read,h]
      · simp only [Step.read,h,if_true]
        simpa only [inv_one] using returnChord_inv (U (s.used b)) 1
    rw [travel]
    refine (returnChord_triangle _ (s.read U b) _).trans ?_
    have chord := returnChord_left (s.read U b) (travel U (b+s.vec) w) 1
    rw [mul_one] at chord
    rw [chord,head]
    simp only [coverReturnReadLinks,List.map_cons,List.sum_cons]
    calc
      _ ≤ ((coverReturnReadLinks (b+s.vec) w).map fun e => returnChord (U e) 1).sum +
          returnChord (U (s.used b)) 1 := add_le_add (ih (b+s.vec)) le_rfl
      _ = _ := add_comm _ _

private theorem cover_return_chord_le_receipts {C : Type*}
    (U : CoverConfig SUtwo) (q : Cover → SUtwo.El) (x : Cover) (v : Walk)
    (closed : stop x v = x) (R : Edge Cover → List C) (f : C → ℝ)
    (edgePay : ∀ e ∈ coverReturnReadLinks x v,
      returnChord (Lattice.gauge q U e) 1 ≤ ((R e).map f).sum) :
    returnChord (travel U x v) 1 ≤ (((coverReturnReadLinks x v).flatMap R).map f).sum := by
  let cost (e : Edge Cover) := ((R e).map f).sum
  have sum_eq (E : List (Edge Cover)) : (E.map cost).sum = ((E.flatMap R).map f).sum := by
    induction E with
    | nil => rfl
    | cons e E ih => simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        List.sum_append,cost,← ih]
  rw [← sum_eq]
  have fold := cover_return_chord_le_reads (Lattice.gauge q U) x v
  have chord : returnChord (travel (Lattice.gauge q U) x v) 1 = returnChord (travel U x v) 1 := by
    rw [travel_gauge,closed]
    conv_lhs => rw [show (1 : SUtwo.El) = q x*1*(q x)⁻¹ by group]
    rw [returnChord_right,returnChord_left]
  rw [chord] at fold
  exact fold.trans (List.sum_le_sum edgePay)

open PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
private theorem wilson_exchange_strip_edge_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ)) :
    ∃ receipts : Edge Cover → List (Cover × Step × Step),
      (∀ E : List (Edge Cover), (E.filter fun e => !(receipts e).isEmpty).Nodup →
        ((E.flatMap receipts).length : ℝ) ≤ ((8*B+2 : ℕ) : ℝ)^2 * nrm (chain w b - chain z b)) ∧
      ∀ (U : CoverConfig SUtwo) (e : Edge Cover),
        (∃ i : Fin w.length, e = ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1) ∨
          e = ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)) →
        returnChord (Lattice.gauge (wilsonStripFrame U b w) U e) 1 ≤
          ((receipts e).map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  classical
  obtain ⟨cells,_,cap,pay⟩ := wilson_exchange_strip_canonical_receipts b w z same B width
  let layer := coverStripLayer b
  let upper (i : ℕ) := ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)
  let lower (i : ℕ) := ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)
  let receipts (e : Edge Cover) :=
    if hi : layer e.1 < w.length then
      if upper (layer e.1) = e ∨ lower (layer e.1) ≠ e then [] else cells ⟨layer e.1,hi⟩
    else []
  have index (i : Fin w.length) : layer (lower i).1 = i :=
    cover_strip_layer_at_cut b z i (same ▸ i.isLt.le)
  have receipt (i : Fin w.length) :
      receipts (lower i) = if upper i = lower i then [] else cells i := by
    unfold receipts
    simp only [index,dif_pos i.isLt,Fin.eta,ne_eq,not_true_eq_false,or_false]
  have lowerCap : (∑ i : Fin w.length,(receipts (lower i)).length) ≤
      ∑ i : Fin w.length,(cells i).length := by
    apply Finset.sum_le_sum
    intro i _
    rw [receipt]
    split_ifs <;> simp
  have inj : Function.Injective (fun i : Fin w.length => lower i) := by
    intro i j eq
    exact Fin.ext ((index i).symm.trans ((congrArg (fun e : Edge Cover => layer e.1) eq).trans (index j)))
  let pool := Finset.univ.image (fun i : Fin w.length => lower i)
  have outside (e : Edge Cover) (he : e ∉ pool) : receipts e = [] := by
    by_cases hi : layer e.1 < w.length
    · have miss : lower (layer e.1) ≠ e := by
        intro eq
        exact he (Finset.mem_image.mpr ⟨⟨layer e.1,hi⟩,Finset.mem_univ _,eq⟩)
      dsimp only [receipts]
      rw [dif_pos hi,if_pos (Or.inr miss)]
    · simp only [receipts,dif_neg hi]
  refine ⟨receipts,?_ ,?_⟩
  · intro E distinct
    let kept := E.filter fun e => !(receipts e).isEmpty
    have sameList (l : List (Edge Cover)) :
        (l.filter fun e => !(receipts e).isEmpty).flatMap receipts = l.flatMap receipts := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        cases h : receipts e <;> simp [h,ih]
    refine le_trans (Nat.cast_le.mpr ?_) cap
    rw [← sameList E]
    change (kept.flatMap receipts).length ≤ _
    rw [List.length_flatMap,← List.sum_toFinset _ distinct]
    calc
      _ = ∑ e ∈ kept.toFinset ∩ pool,(receipts e).length := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro e hE missing
        rw [outside e (fun inPool => missing (Finset.mem_inter.mpr ⟨hE,inPool⟩)),List.length_nil]
      _ ≤ ∑ e ∈ pool,(receipts e).length := Finset.sum_le_sum_of_subset Finset.inter_subset_right
      _ ≤ _ := by
        unfold pool
        rw [Finset.sum_image inj.injOn]
        exact lowerCap
  intro U e he
  have hq := pay U
  let cost (e : Edge Cover) :=
    ((receipts e).map fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum
  have cost0 (e : Edge Cover) : 0 ≤ cost e := by
    exact List.sum_nonneg (fun c hc => by
      obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
      exact norm_nonneg _)
  change returnChord (Lattice.gauge (wilsonStripFrame U b w) U e) 1 ≤ cost e
  obtain ⟨i,hi|hi⟩ := he
  · rw [hi,(hq i).1]
    simpa [returnChord] using cost0 ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)
  · change e = lower i at hi
    subst e
    unfold cost
    rw [receipt]
    split_ifs with shared
    · rw [← shared,(hq i).1]
      simp [returnChord]
    · exact (hq i).2

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
/-- One list of receipts per actual edge pays for every covered closed
walk at once. In particular a walk can start or switch rails at a new
fine intersection. An address's bill is reused exactly as often as that
address occurs in the walk. -/
theorem wilson_exchange_strip_covered_walk_receipts (b : Cover) (w z : List Axis)
    (same : w.length = z.length) (B : ℕ)
    (width : ∀ i ≤ w.length, ∀ a, |cut z i a - cut w i a| ≤ (B : ℤ)) :
    ∃ receipts : Edge Cover → List (Cover × Step × Step),
      (∀ E : List (Edge Cover), (E.filter fun e => !(receipts e).isEmpty).Nodup →
        ((E.flatMap receipts).length : ℝ) ≤ ((8*B+2 : ℕ) : ℝ)^2 * nrm (chain w b - chain z b)) ∧
      ∀ x : Cover, ∀ v : Walk, stop x v = x →
        (∀ e ∈ coverReturnReadLinks x v, ∃ i : Fin w.length,
          e = ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1) ∨
          e = ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)) →
        ∀ U : CoverConfig SUtwo,
          returnChord (travel U x v) 1 ≤
            (((coverReturnReadLinks x v).flatMap receipts).map
              fun c => returnChord (travel U c.1 (signedReturnPlaquette c.2.1 c.2.2)) 1).sum := by
  obtain ⟨R,cap,pay⟩ := wilson_exchange_strip_edge_receipts b w z same B width
  refine ⟨R,cap,fun x v closed covered U => ?_⟩
  exact cover_return_chord_le_receipts U (wilsonStripFrame U b w) x v closed R _
    (fun e he => pay U e (covered e he))

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.LevelBalance in
private theorem refined_words_length_eq (sigma : PisotSpec.Subst 4)
    (u v : List Axis) (balanced : ab u = ab v) (m : ℕ) :
    (u.flatMap (sigma.iter m)).length = (v.flatMap (sigma.iter m)).length := by
  let w := u.flatMap (sigma.iter m)
  let z := v.flatMap (sigma.iter m)
  have a := total_cut w w.length le_rfl
  have b := total_cut z z.length le_rfl
  simp only [cut,List.take_length] at a b
  have same : ab w = ab z := by
    simp only [w,z,ab_flatMap_iter,balanced]
  rw [same,b] at a
  exact_mod_cast a.symm

private theorem receipt_families_sum {J C M : Type*} [Fintype J] [AddCommMonoid M]
    (f : J → List C) (g : C → M) :
    (((Finset.univ : Finset J).toList.flatMap f).map g).sum =
      ∑ j : J, ((f j).map g).sum := by
  classical
  have fold (l : List J) : ((l.flatMap f).map g).sum =
      (l.map fun j => ((f j).map g).sum).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
  rw [fold,← List.sum_toFinset _ (Finset.nodup_toList _)]
  simp

private theorem receipt_family_length {J C : Type*} [Fintype J]
    (part : J → Edge Cover → List C) (E : List (Edge Cover)) :
    let R (e : Edge Cover) := (Finset.univ : Finset J).toList.flatMap (fun j => part j e)
    (E.flatMap R).length = ∑ j : J, (E.flatMap (part j)).length := by
  intro R
  have each (e : Edge Cover) : (R e).length = ∑ j : J, (part j e).length := by
    calc
      _ = ((R e).map (fun _ => (1:ℕ))).sum := by simp
      _ = ∑ j : J, ((part j e).map (fun _ => (1:ℕ))).sum :=
        receipt_families_sum (fun j => part j e) (fun _ => (1:ℕ))
      _ = _ := by simp
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.flatMap_cons,List.length_append,each,ih,Finset.sum_add_distrib]

private theorem receipt_family_filtered_nodup {J C : Type*} [Fintype J]
    (part : J → Edge Cover → List C) (E : List (Edge Cover))
    (distinct : (E.filter fun e => !((Finset.univ : Finset J).toList.flatMap (fun j => part j e)).isEmpty).Nodup)
    (j : J) : (E.filter fun e => !(part j e).isEmpty).Nodup := by
  let R (e : Edge Cover) := (Finset.univ : Finset J).toList.flatMap (fun j => part j e)
  have included (e : Edge Cover) (h : (!(part j e).isEmpty) = true) : (!(R e).isEmpty) = true := by
    have notEmpty : R e ≠ [] := by
      intro no
      have eq := (List.flatMap_eq_nil_iff.mp no) j (by simp)
      simp [eq] at h
    cases hR : R e with
    | nil => exact (notEmpty hR).elim
    | cons => rfl
  have eq : (E.filter fun e => !(R e).isEmpty).filter (fun e => !(part j e).isEmpty) =
      E.filter (fun e => !(part j e).isEmpty) := by
    rw [List.filter_filter]
    apply congrArg (fun g => E.filter g)
    funext e
    by_cases h : (!(part j e).isEmpty) = true
    · rw [h,included e h]
      rfl
    · rw [Bool.eq_false_of_not_eq_true h]
      rfl
  rw [← eq]
  exact List.filter_sublist.nodup distinct

theorem cover_return_read_links_append (x : Cover) (p q : Walk) :
    coverReturnReadLinks x (p++q) =
      coverReturnReadLinks x p ++ coverReturnReadLinks (stop x p) q := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih => simp only [List.cons_append,coverReturnReadLinks,stop,ih]

theorem cover_return_read_links_reverse (x : Cover) (p : Walk) :
    coverReturnReadLinks (stop x p) (reverse p) = (coverReturnReadLinks x p).reverse := by
  induction p generalizing x with
  | nil => rfl
  | cons s p ih =>
    have same : s.rev.used (x+s.vec) = s.used x := by
      rcases s with ⟨i,b|b⟩ <;> simp [Step.rev,Step.used,Step.vec,sub_eq_add_neg]
    simp only [reverse,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,stop]
    change coverReturnReadLinks (stop (x+s.vec) p) (reverse p++[s.rev]) = _
    rw [cover_return_read_links_append,ih,reverse_stop]
    simp only [coverReturnReadLinks,List.reverse_cons,same]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem cover_positive_read_links (b : Cover) (w : List Axis) :
    coverReturnReadLinks b (positiveWalk w) =
      List.ofFn (fun i : Fin w.length => ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)) := by
  induction w generalizing b with
  | nil => simp [positiveWalk,coverReturnReadLinks]
  | cons a w ih =>
    simp only [positiveWalk,List.map_cons,coverReturnReadLinks,List.ofFn_succ,Step.vec_pos]
    change (b,a) :: coverReturnReadLinks (b+step a) (positiveWalk w) = _
    rw [ih]
    congr 1
    · simp [exchangeOccurrence,cut,ab_nil,List.getD]
    · apply congrArg List.ofFn
      funext i
      simp [exchangeOccurrence,cut,List.take_succ_cons,ab_cons,List.getD,add_assoc]
      funext j
      simp [step_apply,Pi.single_apply]


theorem substitution_cover_endpoint (sigma : PisotSpec.Subst 4) (k : ℕ)
    (x : Cover) (i : Axis) :
    stop ((sigma.mat^k).mulVec x) (substitutionReturnPath sigma k i) =
      (sigma.mat^k).mulVec (x+step i) := by
  funext j
  change stop ((sigma.mat^k).mulVec x) (positiveWalk (sigma.iter k i)) j =
    (sigma.mat^k).mulVec (x+step i) j
  rw [positive_cover_stop_count,Matrix.mulVec_add,Pi.add_apply]
  congr 1
  rw [show (step i : Cover) = Pi.single i 1 by funext q; simp [step_apply,Pi.single_apply],
    Matrix.mulVec_single_one]
  exact (sigma.mat_pow_apply k j i).symm

/-- Every fine address has a coarse owner, including a negatively
read step. Reversing a route preserves its physical addresses. -/
theorem cover_refined_reads_have_coarse_owner (sigma : PisotSpec.Subst 4) (m : ℕ) (b : Cover) (p : Walk)
    (e : Edge Cover) (he : e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma m) p)) :
    ∃ l ∈ coverReturnReadLinks b p,
      e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1) (substitutionReturnPath sigma m l.2) := by
  let embed := (sigma.mat^m).mulVec
  let path := substitutionReturnPath sigma m
  induction p generalizing b with
  | nil => simp [refineReturnWalk,coverReturnReadLinks] at he
  | cons s p ih =>
    change e ∈ coverReturnReadLinks (embed b) (replaceReturnStep path s++refineReturnWalk path p) at he
    rw [cover_return_read_links_append,refineStep_stop embed path (substitution_cover_endpoint sigma m)] at he
    rcases List.mem_append.mp he with head|rest
    · refine ⟨s.used b,List.mem_cons_self ..,?_⟩
      rcases s with ⟨i,neg|neg⟩
      · exact head
      · have endp : stop (embed (b-step i)) (path i) = embed b := by
          rw [substitution_cover_endpoint sigma m,sub_add_cancel]
        change e ∈ coverReturnReadLinks (embed b) (reverse (path i)) at head
        rw [← endp,cover_return_read_links_reverse,List.mem_reverse] at head
        exact head
    · obtain ⟨l,hl,share⟩ := ih _ rest
      exact ⟨l,List.mem_cons_of_mem _ hl,share⟩

private def coverPositiveWord (v : Cover) : List Axis :=
  List.replicate (v 0).toNat 0 ++ List.replicate (v 1).toNat 1 ++
    List.replicate (v 2).toNat 2 ++ List.replicate (v 3).toNat 3

open PisotSpec.Subst in
private theorem cover_positive_word_counts (v : Cover) (h : ∀ a, 0 ≤ v a) :
    ab (coverPositiveWord v) = v := by
  funext i
  fin_cases i <;>
    simp [ab,coverPositiveWord,List.count_append,List.count_replicate,h]

open PisotSpec.Subst in
/-- Complete all edges of an arbitrary finite integer chart to
positive words with the same endpoints. Each original edge occupies
its exact prefix coordinate in its completed route. -/
theorem cover_edges_complete_balanced (E : Finset (Edge Cover)) :
    ∃ (o : Cover) (u : List Axis) (words : E → List Axis),
      (∀ j, ab u = ab (words j)) ∧
      ∀ j : E, ∃ pre post : List Axis, words j = (pre++[j.1.2])++post ∧ o+ab pre = j.1.1 := by
  classical
  let B (i : Axis) := E.sup fun e => (e.1 i).natAbs
  let o : Cover := fun i => -(B i:ℤ)
  let q : Cover := fun i => (B i:ℤ)+1
  have left (j : E) (i : Axis) : 0 ≤ (j.1.1-o) i := by
    have bound : (j.1.1 i).natAbs ≤ B i := Finset.le_sup (f := fun e : Edge Cover => (e.1 i).natAbs) j.2
    change 0 ≤ j.1.1 i - -(B i:ℤ)
    omega
  have right (j : E) (i : Axis) : 0 ≤ (q-j.1.1-(step j.1.2 : Cover)) i := by
    have bound : (j.1.1 i).natAbs ≤ B i := Finset.le_sup (f := fun e : Edge Cover => (e.1 i).natAbs) j.2
    change 0 ≤ (B i:ℤ)+1-j.1.1 i-step j.1.2 i
    have stepLe : step j.1.2 i ≤ (1:ℤ) := by
      by_cases eq : i = j.1.2 <;> simp [step_apply,eq]
    omega
  let pre (j : E) := coverPositiveWord (j.1.1-o)
  let post (j : E) := coverPositiveWord (q-j.1.1-step j.1.2)
  let words (j : E) := (pre j++[j.1.2])++post j
  let u := coverPositiveWord (q-o)
  have hu : ab u = q-o := cover_positive_word_counts _ (fun i => by
    change 0 ≤ (B i:ℤ)+1 - -(B i:ℤ)
    omega)
  have hp (j : E) : ab (pre j) = j.1.1-o := cover_positive_word_counts _ (left j)
  have hs (j : E) : ab (post j) = q-j.1.1-step j.1.2 := cover_positive_word_counts _ (right j)
  refine ⟨o,u,words,?_ ,fun j => ⟨pre j,post j,rfl,?_⟩⟩
  · intro j
    have one : ab [j.1.2] = step j.1.2 := by
      rw [ab_cons,ab_nil,add_zero]
      funext i
      simp [step_apply,Pi.single_apply]
    unfold words
    rw [hu,ab_append,ab_append,hp,hs,one]
    abel
  · rw [hp]
    abel

/-- The actual oriented addresses of the substituted edges of a finite
integer chart. Different coarse edges may share fine addresses. -/
def pisotRefinedCoverEdges (sigma : PisotSpec.Subst 4) (m : ℕ) (E : Finset (Edge Cover)) :
    Finset (Edge Cover) :=
  E.biUnion fun l => (coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
    (substitutionReturnPath sigma m l.2)).toFinset

theorem cover_refined_reads_in_chart (sigma : PisotSpec.Subst 4) (m : ℕ)
    (E : Finset (Edge Cover)) (b : Cover) (p : Walk)
    (hc : ∀ e ∈ coverReturnReadLinks b p, e ∈ E) :
    ∀ e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma m) p), e ∈ pisotRefinedCoverEdges sigma m E := by
  intro e he
  obtain ⟨l,hl,hr⟩ := cover_refined_reads_have_coarse_owner sigma m b p e he
  exact Finset.mem_biUnion.mpr ⟨l,hc l hl,List.mem_toFinset.mpr hr⟩

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem cover_refined_edge_is_completed_read (sigma : PisotSpec.Subst 4) (m : ℕ)
    (o : Cover) (l : Edge Cover) (word pre post : List Axis)
    (complete : word = (pre++[l.2])++post) (base : o+ab pre = l.1)
    (e : Edge Cover) (he : e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
      (substitutionReturnPath sigma m l.2)) :
    ∃ i : Fin (word.flatMap (sigma.iter m)).length,
      e = ((exchangeOccurrence ((sigma.mat^m).mulVec o) (word.flatMap (sigma.iter m)) i).2,
        (exchangeOccurrence ((sigma.mat^m).mulVec o) (word.flatMap (sigma.iter m)) i).1) := by
  let embed := (sigma.mat^m).mulVec
  let path := substitutionReturnPath sigma m
  let prePath := positiveWalk (pre.flatMap (sigma.iter m))
  let postPath := positiveWalk (post.flatMap (sigma.iter m))
  have reach : stop (embed o) prePath = embed l.1 := by
    have endpoint : stop (embed o) prePath = embed o+ab (pre.flatMap (sigma.iter m)) := by
      funext i
      exact positive_cover_stop_count _ _ i
    rw [endpoint,ab_flatMap_iter,← Matrix.mulVec_add,base]
  have split : positiveWalk (word.flatMap (sigma.iter m)) = (prePath++path l.2)++postPath := by
    rw [complete,List.flatMap_append,List.flatMap_append,List.flatMap_singleton]
    simp only [positiveWalk,List.map_append,prePath,postPath,path,substitutionReturnPath]
  have mem : e ∈ coverReturnReadLinks (embed o) (positiveWalk (word.flatMap (sigma.iter m))) := by
    rw [split,cover_return_read_links_append,cover_return_read_links_append,reach]
    exact List.mem_append_left _ (List.mem_append_right _ he)
  rw [cover_positive_read_links,List.mem_ofFn] at mem
  obtain ⟨i,hi⟩ := mem
  exact ⟨i,hi.symm⟩

/-- The coarse temporal edges selected on a rail with two intervening
edges. The intervening edges leave room for both native staple windows. -/
def spacedCoverTimeEdge (a : Axis) (origin : Cover) (i : ℕ) : Edge Cover :=
  (origin + ((3:ℤ)*(i:ℤ)) • (step a : Cover),a)

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem cover_positive_read_coord_interval (b : Cover) (w : List Axis)
    (e : Edge Cover) (he : e ∈ coverReturnReadLinks b (positiveWalk w)) (a : Axis) :
    b a ≤ e.1 a ∧ e.1 a ≤ b a+(w.count a:ℤ) := by
  rw [cover_positive_read_links,List.mem_ofFn] at he
  obtain ⟨i,rfl⟩ := he
  change b a ≤ b a + ((w.take i).count a:ℤ) ∧
    b a + ((w.take i).count a:ℤ) ≤ b a+(w.count a:ℤ)
  have count : ((w.take i).count a:ℤ) ≤ (w.count a:ℤ) := by
    exact_mod_cast List.Sublist.count_le a (List.take_sublist (i:ℕ) w)
  exact ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),add_le_add le_rfl count⟩

private theorem cover_layer_first_crossing (c x : Cover) (r : ℕ) (s : Step)
    (left : coverStripLayer c x ≤ r) (right : r < coverStripLayer c (x+s.vec)) :
    coverStripLayer c (s.used x).1 = r := by
  rcases s with ⟨i,neg|neg⟩
  · have stepSum : (∑ j : Axis, (step i : Cover) j) = 1 := by simp [step_apply]
    have eq : (∑ j : Axis, ((x+(step i : Cover))-c) j) = (∑ j : Axis, (x-c) j)+1 := by
      rw [show x+(step i : Cover)-c = x-c+step i by abel]
      simp only [Pi.add_apply,Finset.sum_add_distrib,stepSum]
    change (∑ j : Axis, (x-c) j).toNat ≤ r at left
    change r < (∑ j : Axis, ((x+(step i : Cover))-c) j).toNat at right
    rw [eq] at right
    change (∑ j : Axis, (x-c) j).toNat = r
    omega
  · have stepSum : (∑ j : Axis, (step i : Cover) j) = 1 := by simp [step_apply]
    have eq : (∑ j : Axis, ((x-(step i : Cover))-c) j) = (∑ j : Axis, (x-c) j)-1 := by
      rw [show x-(step i : Cover)-c = x-c-step i by abel]
      simp only [Pi.sub_apply,Finset.sum_sub_distrib,stepSum]
    change (∑ j : Axis, (x-c) j).toNat ≤ r at left
    have advance : x+({dir := i, neg := true} : Step).vec = x-step i := by
      simp [Step.vec,sub_eq_add_neg]
    rw [advance] at right
    change r < (∑ j : Axis, ((x-(step i : Cover))-c) j).toNat at right
    rw [eq] at right
    omega

/-- If a chart layer has one physical edge, a signed route crossing
that layer must read that edge. Intersections and reverse reads do
not provide another crossing. -/
theorem cover_chart_singleton_layer_separates
    (c : Cover) (C : Finset (Edge Cover)) (e : Edge Cover)
    (unique : ∀ d ∈ C, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e)
    (x : Cover) (p : Walk)
    (covered : ∀ d ∈ coverReturnReadLinks x p, d ∈ C)
    (left : coverStripLayer c x ≤ coverStripLayer c e.1)
    (right : coverStripLayer c e.1 < coverStripLayer c (stop x p)) :
    e ∈ coverReturnReadLinks x p := by
  induction p generalizing x with
  | nil => exact (not_lt_of_ge left right).elim
  | cons s p ih =>
    by_cases crosses : coverStripLayer c e.1 < coverStripLayer c (x+s.vec)
    · have eq := unique (s.used x) (covered _ (List.mem_cons_self ..))
        (cover_layer_first_crossing c x _ s left crosses)
      exact List.mem_cons.mpr (Or.inl eq.symm)
    · exact List.mem_cons_of_mem _ (ih (x+s.vec)
        (fun d hd => covered d (List.mem_cons_of_mem _ hd)) (le_of_not_gt crosses) right)


open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
private theorem positive_cover_read_layer_mono (c x : Cover) (w : List Axis) (e : Edge Cover)
    (he : e ∈ coverReturnReadLinks x (positiveWalk w)) :
    coverStripLayer c x ≤ coverStripLayer c e.1 := by
  rw [cover_positive_read_links,List.mem_ofFn] at he
  obtain ⟨i,rfl⟩ := he
  unfold coverStripLayer
  apply Int.toNat_le_toNat
  apply Finset.sum_le_sum
  intro d _
  change x d-c d ≤ x d+cut w i d-c d
  unfold cut ab
  have : (0:ℤ) ≤ ((w.take i).count d:ℤ) := Nat.cast_nonneg _
  linarith

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- A positive chart path through a chosen address splits at its
unique occurrence. The prefix and the suffix retain their ordered
reads and both avoid the pivot. -/
theorem cover_positive_pivot_factor (b : Cover) (w : List Axis) (e : Edge Cover)
    (he : e ∈ coverReturnReadLinks b (positiveWalk w)) :
    ∃ lead trail : Walk,
      positiveWalk w = lead++posDir e.2::trail ∧
      stop b lead = e.1 ∧
      e ∉ coverReturnReadLinks b lead ∧
      e ∉ coverReturnReadLinks (e.1+step e.2) trail := by
  let f (i : Fin w.length) : Edge Cover := ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)
  have nodup : (coverReturnReadLinks b (positiveWalk w)).Nodup := by
    rw [cover_positive_read_links]
    apply List.nodup_ofFn_ofInjective
    intro i j same
    change f i = f j at same
    have h (k : Fin w.length) : coverStripLayer b (f k).1 = k :=
      cover_strip_layer_at_cut b w k k.isLt.le
    exact Fin.ext ((h i).symm.trans ((congrArg (fun z : Edge Cover => coverStripLayer b z.1) same).trans (h j)))
  rw [cover_positive_read_links,List.mem_ofFn] at he
  obtain ⟨i,hi⟩ := he
  let lead := positiveWalk (w.take i)
  let trail := positiveWalk (w.drop (i.val+1))
  have label : w[i.val] = e.2 := by
    simpa [exchangeOccurrence,List.getD,List.getElem?_eq_getElem i.isLt] using congrArg Prod.snd hi
  have root : stop b lead = e.1 := by
    have h : stop b lead = b+cut w i := by
      funext j
      exact positive_cover_stop_count _ _ _
    exact h.trans (congrArg Prod.fst hi)
  have word : positiveWalk w = lead++posDir e.2::trail := by
    conv_lhs =>
      rw [← List.take_append_drop i.val w,List.drop_eq_getElem_cons i.isLt,label]
    exact List.map_append
  rw [word,cover_return_read_links_append,root] at nodup
  change (coverReturnReadLinks b lead ++ e :: coverReturnReadLinks (e.1+step e.2) trail).Nodup at nodup
  have pieces := List.nodup_append.mp nodup
  refine ⟨lead,trail,word,root,?_,(List.nodup_cons.mp pieces.2.1).1⟩
  intro h
  exact pieces.2.2 e h e (List.mem_cons_self ..) rfl

/-- If the endpoints straddle a singleton layer, a rising leg followed
by a reversed rising leg crosses it exactly once in the positive
direction. The falling leg stays on the far side of that layer. -/
theorem cover_chart_rise_return_pivot (c : Cover) (C : Finset (Edge Cover)) (e : Edge Cover)
    (unique : ∀ d ∈ C, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e)
    (x y : Cover) (u v : List Axis)
    (peak : stop x (positiveWalk u) = stop y (positiveWalk v))
    (covered : ∀ d ∈ coverReturnReadLinks x (positiveWalk u++reverse (positiveWalk v)), d ∈ C)
    (left : coverStripLayer c x ≤ coverStripLayer c e.1)
    (right : coverStripLayer c e.1 < coverStripLayer c y) :
    ∃ lead trail : Walk,
      positiveWalk u++reverse (positiveWalk v) = lead++posDir e.2::trail ∧
      stop x lead = e.1 ∧
      e ∉ coverReturnReadLinks x lead ∧
      e ∉ coverReturnReadLinks (e.1+step e.2) trail := by
  have endpoint : stop x (positiveWalk u++reverse (positiveWalk v)) = y := by
    rw [stop_append,peak,reverse_stop]
  have cross := cover_chart_singleton_layer_separates c C e unique x
    (positiveWalk u++reverse (positiveWalk v)) covered left (by rwa [endpoint])
  have tail_free : e ∉ coverReturnReadLinks (stop x (positiveWalk u)) (reverse (positiveWalk v)) := by
    rw [peak,cover_return_read_links_reverse,List.mem_reverse]
    exact fun h => (not_le_of_gt right) (positive_cover_read_layer_mono c y v e h)
  rw [cover_return_read_links_append] at cross
  have head := (List.mem_append.mp cross).resolve_right tail_free
  obtain ⟨lead,trail,word,root,lead_free,trail_free⟩ := cover_positive_pivot_factor x u e head
  have join : stop (e.1+step e.2) trail = stop x (positiveWalk u) := by
    rw [word,stop_append,root,stop,Step.vec_pos]
  refine ⟨lead,trail++reverse (positiveWalk v),?_,root,lead_free,?_⟩
  · rw [word,List.append_assoc,List.cons_append]
  · rw [cover_return_read_links_append,join]
    exact fun h => (List.mem_append.mp h).elim trail_free tail_free

/-- Project the integer cover to a finite Wilson lattice coordinatewise. -/
def exchangeTorusSite (n : Side) (b : Cover) : Site n := fun i => b i

private theorem exchange_torus_sub_step (n : Side) (b : Cover) (a : Axis) :
    exchangeTorusSite n (b-step a) = exchangeTorusSite n b-step a := by
  funext i
  by_cases h : i = a <;> simp [exchangeTorusSite,step_apply,h]

theorem exchange_torus_travel_links {H : Type*} [Group H] (n : Side) (U : Links (Per n) H)
    (b : Cover) (w : Walk) :
    travel (fun e => U (exchangeTorusSite n e.1,e.2)) b w = travel U (exchangeTorusSite n b) w := by
  induction w generalizing b with
  | nil => rfl
  | cons e w ih =>
    simp only [travel,ih]
    have plus : exchangeTorusSite n (b+e.vec) = exchangeTorusSite n b+e.vec := by
      funext i
      rcases e with ⟨a,t|t⟩ <;> by_cases h : i = a <;>
        simp [exchangeTorusSite,Step.vec,step_apply,h]
    rw [plus]
    rcases e with ⟨a,t|t⟩ <;> simp [Step.read,Step.used,exchange_torus_sub_step]

theorem exchange_torus_travel (n : Side) (U : Config SUtwo n) (b : Cover) (w : Walk) :
    travel (fun e => U (exchangeTorusSite n e.1,e.2)) b w = travel U (exchangeTorusSite n b) w :=
  exchange_torus_travel_links n U b w

private theorem exchange_torus_corner (n : Side) (b : Cover) (d e : Step) :
    exchangeTorusSite n (signedPlaquetteCorner b d e) =
      signedPlaquetteCorner (exchangeTorusSite n b) d e := by
  rcases d with ⟨d,s|s⟩ <;> rcases e with ⟨e,t|t⟩ <;>
    simp [signedPlaquetteCorner,exchange_torus_sub_step]

/-- An ordered return paid by a field-independent list of actual based
plaquettes. The unsquared estimate can be applied after another pullback. -/
def ReturnReceiptBudget (b : Cover) (w : Walk) (N : ℕ) : Prop :=
  ∃ cells : List (Cover × Axis × Axis), cells.length ≤ N ∧
    ∀ U : CoverConfig SUtwo, returnChord (travel U b w) 1 ≤
      (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum

theorem cover_travel_shift_links {H : Type*} [Group H] (U : Links ℤ H) (t x : Cover) (w : Walk) :
    travel (fun e => U (t+e.1,e.2)) x w = travel U (t+x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons d w ih =>
    simp only [travel, ih, ← add_assoc]
    rcases d with ⟨i,h|h⟩ <;> simp [Step.read,Step.used,sub_eq_add_neg,add_assoc]

theorem cover_travel_shift (U : CoverConfig SUtwo) (t x : Cover) (w : Walk) :
    travel (fun e => U (t+e.1,e.2)) x w = travel U (t+x) w :=
  cover_travel_shift_links U t x w

theorem ReturnReceiptBudget.translate {b : Cover} {w : Walk} {N : ℕ}
    (h : ReturnReceiptBudget b w N) (t : Cover) : ReturnReceiptBudget (t+b) w N := by
  obtain ⟨cells,len,pay⟩ := h
  refine ⟨cells.map (fun c => (t+c.1,c.2)),by simpa only [List.length_map] using len,?_⟩
  intro U
  have e := pay (fun e => U (t+e.1,e.2))
  simp only [cover_travel_shift] at e
  simp only [List.map_map]
  exact e

/-- Replace every receipt by its own refined receipt list. Both the
multiplicity and the ordering of the Wilson read are respected. -/
theorem ReturnReceiptBudget.refine {b : Cover} {w : Walk} {N : ℕ}
    (h : ReturnReceiptBudget b w N) (sigma : PisotSpec.Subst 4) (k Q : ℕ)
    (squarePay : ∀ x : Cover, ∀ i j : Axis,
      ReturnReceiptBudget ((sigma.mat^k).mulVec x)
        (refineReturnWalk (substitutionReturnPath sigma k) (square i j)) Q) :
    ReturnReceiptBudget ((sigma.mat^k).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma k) w) (N*Q) := by
  classical
  obtain ⟨cells,len,pay⟩ := h
  choose L Llen Lpay using squarePay
  let expand (c : Cover × Axis × Axis) := L c.1 c.2.1 c.2.2
  have count (xs : List (Cover × Axis × Axis)) : (xs.flatMap expand).length ≤ xs.length*Q := by
    induction xs with
    | nil => simp
    | cons c xs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      exact (add_le_add (Llen c.1 c.2.1 c.2.2) ih).trans_eq (add_comm _ _)
  refine ⟨cells.flatMap expand,(count cells).trans (Nat.mul_le_mul_right Q len),?_⟩
  intro U
  let V := pullReturnField (sigma.mat^k).mulVec (substitutionReturnPath sigma k) U
  have pull (x : Cover) (p : Walk) : travel V x p =
      travel U ((sigma.mat^k).mulVec x) (refineReturnWalk (substitutionReturnPath sigma k) p) :=
    refine_return_travel _ _ (substitution_cover_endpoint sigma k) U x p
  rw [← pull]
  refine (pay V).trans ?_
  let f (c : Cover × Axis × Axis) := returnChord (travel U c.1 (square c.2.1 c.2.2)) 1
  change _ ≤ ((cells.flatMap expand).map f).sum
  clear len pay
  induction cells with
  | nil => simp
  | cons c cells ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append]
    refine add_le_add ?_ ih
    rw [pull]
    exact Lpay c.1 c.2.1 c.2.2 U

private theorem substitution_cover_refine_compose (sigma : PisotSpec.Subst 4)
    (k m : ℕ) (w : Walk) :
    refineReturnWalk (substitutionReturnPath sigma m)
      (refineReturnWalk (substitutionReturnPath sigma k) w) =
        refineReturnWalk (substitutionReturnPath sigma (k+m)) w := by
  rw [refine_return_compose]
  congr 1
  funext i
  exact substitution_return_path_compose sigma k m i

/-- A contracting receipt budget at one substitution depth iterates
on the same ordered return from any already certified depth. -/
theorem ReturnReceiptBudget.iterate {w : Walk} {b : Cover} {N : ℕ}
    (sigma : PisotSpec.Subst 4) (k Q r : ℕ)
    (initial : ReturnReceiptBudget ((sigma.mat^r).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma r) w) N)
    (squarePay : ∀ x : Cover, ∀ i j : Axis,
      ReturnReceiptBudget ((sigma.mat^k).mulVec x)
        (refineReturnWalk (substitutionReturnPath sigma k) (square i j)) Q)
    (j : ℕ) :
    ReturnReceiptBudget ((sigma.mat^(r+j*k)).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma (r+j*k)) w) (N*Q^j) := by
  induction j with
  | zero => simpa using initial
  | succ j ih =>
    have h := ih.refine sigma k Q squarePay
    rw [substitution_cover_refine_compose,Matrix.mulVec_mulVec,← pow_add] at h
    simpa only [Nat.succ_mul,add_assoc,pow_succ,mul_assoc,add_comm k (r+j*k)] using h

section Ladder

variable {G : Type*} [Group G]

/-- Ordered transport along one rail with initial frame equal to identity. -/
def ladderPrefix (a : ℕ → G) : ℕ → G
  | 0 => 1
  | i+1 => ladderPrefix a i * a i

/-- The based discrepancy at the current rung. -/
def ladderReturn (upper lower rung : ℕ → G) (i : ℕ) : G :=
  ladderPrefix upper i * rung i * (ladderPrefix lower i)⁻¹

/-- The cycle around one cell in the ladder. -/
def ladderCycle (upper lower rung : ℕ → G) (i : ℕ) : G :=
  upper i * rung (i+1) * (lower i)⁻¹ * (rung i)⁻¹

theorem ladder_return_step (upper lower rung : ℕ → G) (i : ℕ) :
    ladderReturn upper lower rung (i+1) =
      (ladderPrefix upper i * ladderCycle upper lower rung i * (ladderPrefix upper i)⁻¹) *
        ladderReturn upper lower rung i := by
  simp only [ladderReturn,ladderCycle,ladderPrefix]
  group

/-- Gauge fix the upper rail and all rungs. The remaining lower rail
reads precisely the conjugated inverses of the cell cycles. -/
theorem ladder_tree_gauge (upper lower rung : ℕ → G) :
    ∃ frameUpper frameLower : ℕ → G,
      frameUpper 0 = 1 ∧
      ∀ i,
        frameUpper i * upper i * (frameUpper (i+1))⁻¹ = 1 ∧
        frameUpper i * rung i * (frameLower i)⁻¹ = 1 ∧
        frameLower i * lower i * (frameLower (i+1))⁻¹ =
          frameUpper i * (ladderCycle upper lower rung i)⁻¹ * (frameUpper i)⁻¹ := by
  refine ⟨ladderPrefix upper,fun i => ladderPrefix upper i * rung i,rfl,?_⟩
  intro i
  simp only [ladderPrefix,ladderCycle]
  constructor
  · group
  constructor <;> group

/-- The relative frame along each common run can be chosen even for
independent fields. An unmatched edge starts a new component. -/
def ladderCommonFrame (upper lower : ℕ → G) (matched : ℕ → Bool) : ℕ → G
  | 0 => 1
  | i+1 => if matched i then (upper i)⁻¹ * ladderCommonFrame upper lower matched i * lower i else 1

theorem ladder_common_edge_gauge (upper lower : ℕ → G) (matched : ℕ → Bool)
    (i : ℕ) (hi : matched i = true) :
    ladderCommonFrame upper lower matched i * lower i *
      (ladderCommonFrame upper lower matched (i+1))⁻¹ = upper i := by
  rw [ladderCommonFrame,if_pos hi]
  group

end Ladder

/-- A closed cover path keeps only ordinary plaquette receipts. -/
theorem ReturnReceiptBudget.of_closed (b : Cover) (w : Walk) (closed : stop b w = b) :
    ReturnReceiptBudget b w (w.length^2) := by
  obtain ⟨cells,len,pay⟩ := signed_return_filling_budget (R := ℤ) w
  have zero (d : Axis) : signedAxisDisplacement w d = 0 := by
    have h := congrFun closed d
    rw [cover_signed_stop] at h
    omega
  refine ⟨cells.map (fun c => (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2,c.2.1.dir,c.2.2.dir)),
    by simpa only [List.length_map] using len,?_⟩
  intro U
  have h := pay U b
  rw [signed_return_normal_word_empty_of_zero_displacement w zero] at h
  have he (c : Walk × Step × Step) :
      returnChord (travel U (stop b c.1) (signedReturnPlaquette c.2.1 c.2.2)) 1 =
      returnChord (travel U (signedPlaquetteCorner (stop b c.1) c.2.1 c.2.2)
        (square c.2.1.dir c.2.2.dir)) 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change returnChord _ 1 ^ 2 = returnChord _ 1 ^ 2
    rw [return_chord_identity_sq,return_chord_identity_sq,signed_plaquette_price]
  simpa only [travel,List.map_map,Function.comp_def,he] using h

/-- A matched rung has zero cell holonomy in the common relative frame. -/
theorem ladder_common_cycle_identity {G : Type*} [Group G]
    (upper lower : ℕ → G) (matched : ℕ → Bool)
    (i : ℕ) (hi : matched i = true) :
    ladderCycle upper lower (ladderCommonFrame upper lower matched) i = 1 := by
  unfold ladderCycle
  rw [ladderCommonFrame,if_pos hi]
  group

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The Wilson read on the actual word is the ordered rail product.
The matched addresses are the original occurrence-indexed Pisot tiles. -/
theorem exchange_ladder_prefix (U : CoverConfig SUtwo) (b : Cover)
    (w : List Axis) (j : ℕ) (hj : j ≤ w.length) :
    ladderPrefix (fun i => U ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)) j =
      travel U b (positiveWalk (w.take j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : j < w.length := hj
    have take : w.take (j+1) = w.take j ++ [w[j]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem h]
      rfl
    have pos : stop b (positiveWalk (w.take j)) = b+cut w j := by
      funext d
      exact positive_cover_stop_count b _ d
    rw [ladderPrefix,ih h.le,take,show positiveWalk (w.take j ++ [w[j]]) =
      positiveWalk (w.take j) ++ [posDir w[j]] by exact List.map_append,travel_append,pos]
    simp [exchangeOccurrence,List.getD,List.getElem?_eq_getElem h,travel]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The physical ordered exchange is the terminal ladder return.
On the same field a shared occurrence has empty neighbouring rungs
and gives an identity cycle. -/
theorem wilson_exchange_ladder (U : CoverConfig SUtwo) (b : Cover) (u v : List Axis) :
    let w := u++v
    let z := v++u
    let upper := fun i => U ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1)
    let lower := fun i => U ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1)
    let rung := fun i => travel U (b+cut w i)
      (coverConnector (b+cut w i) (b+cut z i))
    travel U b (exchangedReturnWalk u v) = ladderReturn upper lower rung w.length ∧
      ∀ i < w.length, exchangeOccurrence b w i = exchangeOccurrence b z i →
        ladderCycle upper lower rung i = 1 := by
  dsimp only
  let w := u++v
  let z := v++u
  let x (i : ℕ) := b+cut w i
  let y (i : ℕ) := b+cut z i
  have len : w.length = z.length := by simp [w,z,add_comm]
  have stepSite (W : List Axis) (i : ℕ) (hi : i < W.length) :
      b+cut W (i+1) = (b+cut W i)+step (W.getD i 0) := by
    have take : W.take (i+1) = W.take i ++ [W[i]] := by
      rw [List.take_add_one,List.getElem?_eq_getElem hi]
      rfl
    have one : ab [W[i]] = step W[i] := by
      rw [ab_cons,ab_nil,add_zero]
      funext d
      simp [step_apply,Pi.single_apply]
    simp only [cut,take,ab_append,one,add_assoc,List.getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have full : x w.length = y w.length := by
    have hz : z.take w.length = z := List.take_of_length_le (by omega)
    change b+ab (w.take w.length) = b+ab (z.take w.length)
    rw [List.take_length,hz]
    simp only [w,z,ab_append]
    rw [add_comm (ab u) (ab v)]
  constructor
  · rw [wilson_word_exchange_holonomy]
    unfold ladderReturn
    rw [exchange_ladder_prefix U b w w.length le_rfl,exchange_ladder_prefix U b z w.length len.le,
      List.take_length,List.take_of_length_le len.ge]
    change _ = travel U b (positiveWalk w) *
      travel U (x w.length) (coverConnector (x w.length) (y w.length)) *
        (travel U b (positiveWalk z))⁻¹
    rw [full,cover_connector_self]
    simp [travel,w,z]
  · intro i hi eq
    have base : x i = y i := congrArg Prod.snd eq
    have label : w.getD i 0 = z.getD i 0 := congrArg Prod.fst eq
    have next : x (i+1) = y (i+1) := by
      dsimp [x,y]
      rw [stepSite w i hi,stepSite z i (len ▸ hi),label]
      exact congrArg (fun site : Cover => site + step (z.getD i 0)) base
    unfold ladderCycle
    change U ((exchangeOccurrence b w i).2,(exchangeOccurrence b w i).1) *
      travel U (x (i+1)) (coverConnector (x (i+1)) (y (i+1))) *
      (U ((exchangeOccurrence b z i).2,(exchangeOccurrence b z i).1))⁻¹ *
      (travel U (x i) (coverConnector (x i) (y i)))⁻¹ = _
    rw [next,base,cover_connector_self,cover_connector_self,eq]
    simp [travel,z]

/-- The same ordered substitution return defines a pullback of a
genuine torus Wilson field. Each link keeps its original ordered
Wilson product at the refined address. -/
def substitutionTorusReturnField (sigma : PisotSpec.Subst 4) (m : ℕ) {n : Side}
    (U : Config SUtwo n) : Config SUtwo n :=
  pullReturnField (((sigma.mat^m).map (Int.castRingHom (Per n))).mulVec)
    (substitutionReturnPath sigma m) U

private theorem substitution_torus_site_mulVec (sigma : PisotSpec.Subst 4) (m : ℕ)
    (n : Side) (b : Cover) :
    exchangeTorusSite n ((sigma.mat^m).mulVec b) =
      (((sigma.mat^m).map (Int.castRingHom (Per n))).mulVec (exchangeTorusSite n b)) := by
  funext i
  simp [exchangeTorusSite, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]

/-- The coarse Wilson reading and the refined Wilson return are
the same group element, on the actual torus and at the mapped base. -/
theorem substitution_torus_return_field_read (sigma : PisotSpec.Subst 4) (m : ℕ)
    {n : Side} (U : Config SUtwo n) (b : Cover) (w : Walk) :
    travel (substitutionTorusReturnField sigma m U) (exchangeTorusSite n b) w =
      travel U (exchangeTorusSite n ((sigma.mat^m).mulVec b))
        (refineReturnWalk (substitutionReturnPath sigma m) w) := by
  let liftU : CoverConfig SUtwo := fun e => U (exchangeTorusSite n e.1,e.2)
  have h : (fun e : Cover × Axis => substitutionTorusReturnField sigma m U (exchangeTorusSite n e.1,e.2)) =
      pullReturnField (sigma.mat^m).mulVec (substitutionReturnPath sigma m) liftU := by
    funext e
    change travel U (((sigma.mat^m).map (Int.castRingHom (Per n))).mulVec (exchangeTorusSite n e.1))
      (substitutionReturnPath sigma m e.2) = _
    rw [← substitution_torus_site_mulVec]
    exact (exchange_torus_travel n U ((sigma.mat^m).mulVec e.1) (substitutionReturnPath sigma m e.2)).symm
  rw [← exchange_torus_travel, h,
    refine_return_travel _ _ (substitution_cover_endpoint sigma m), exchange_torus_travel]

section LadderCoverage

variable {G : Type*} [Group G]

/-- A ladder cell read in the frame of the root. -/
def ladderBasedCycle (upper lower rung : ℕ → G) (i : ℕ) : G :=
  ladderPrefix upper i * ladderCycle upper lower rung i * (ladderPrefix upper i)⁻¹

/-- The based cell cycles are complete coordinates for rooted gauge
equivalence on the ladder. All three families of links are recovered
up to vertex frames from these reads. -/
theorem ladder_based_cycles_complete
    (a b c a' b' c' : ℕ → G) :
    (∀ i, ladderBasedCycle a b c i = ladderBasedCycle a' b' c' i) ↔
      ∃ x y : ℕ → G, x 0 = 1 ∧ ∀ i,
        x i * a i * (x (i+1))⁻¹ = a' i ∧
        y i * b i * (y (i+1))⁻¹ = b' i ∧
        x i * c i * (y i)⁻¹ = c' i := by
  constructor
  · intro h
    let P := ladderPrefix a
    let P' := ladderPrefix a'
    let x i := (P' i)⁻¹*P i
    let y i := (P' i*c' i)⁻¹*(P i*c i)
    refine ⟨x,y,by simp [x,P,P',ladderPrefix],?_⟩
    intro i
    refine ⟨?_,?_,?_⟩
    · simp only [x,P,P',ladderPrefix]
      group
    · have e := congrArg Inv.inv (h i)
      have normForm (A D R : ℕ → G) :
          (ladderBasedCycle A D R i)⁻¹ =
            (ladderPrefix A i*R i)*D i*(ladderPrefix A (i+1)*R (i+1))⁻¹ := by
        simp only [ladderBasedCycle,ladderCycle,ladderPrefix]
        group
      rw [normForm,normForm] at e
      change (P i*c i)*b i*(P (i+1)*c (i+1))⁻¹ =
        (P' i*c' i)*b' i*(P' (i+1)*c' (i+1))⁻¹ at e
      calc
        y i*b i*(y (i+1))⁻¹ =
            (P' i*c' i)⁻¹*((P i*c i)*b i*(P (i+1)*c (i+1))⁻¹)*(P' (i+1)*c' (i+1)) := by
          dsimp [y]
          group
        _ = b' i := by rw [e]; group
    · dsimp [x,y]
      group
  · rintro ⟨x,y,root,h⟩ i
    have pref (j) : ladderPrefix a' j = ladderPrefix a j * (x j)⁻¹ := by
      induction j with
      | zero => simp [ladderPrefix,root]
      | succ j ih =>
        rw [ladderPrefix,ladderPrefix,ih,← (h j).1]
        group
    have cycle : ladderCycle a' b' c' i = x i*ladderCycle a b c i*(x i)⁻¹ := by
      unfold ladderCycle
      rw [← (h i).1,← (h i).2.1,← (h i).2.2,← (h (i+1)).2.2]
      group
    rw [ladderBasedCycle,ladderBasedCycle,pref,cycle]
    group

end LadderCoverage

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- A positive occurrence lies between the start and the full coordinate count. -/
theorem cover_positive_occurrence_coord_interval (b : Cover) (w : List Axis)
    (e : Edge Cover) (he : e ∈ coverReturnReadLinks b (positiveWalk w)) (a : Axis) :
    b a ≤ e.1 a ∧ e.1 a ≤ b a+(w.count a:ℤ) :=
  cover_positive_read_coord_interval b w e he a

end

end Foundations.Substitutions.WilsonTick
