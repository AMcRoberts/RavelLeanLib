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

/-- The incidence matrix still controls the endpoints, with the
original period lattice transformed by its actual power. -/
def substitutionMatrixRatio (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0) (k : ℕ) :
    MatrixRatio :=
  ⟨σ.mat^k, Λ, by rw [Matrix.det_pow]; exact pow_ne_zero _ det⟩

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

theorem substitution_return_endpoint (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0)
    (k : ℕ) (x : Cover) (i : Axis) :
    stop ((substitutionMatrixRatio σ Λ det k).blockMap x) (substitutionReturnPath σ k i) =
      (substitutionMatrixRatio σ Λ det k).blockMap (x+step i) := by
  let g := substitutionMatrixRatio σ Λ det k
  funext j
  change stop (g.blockMap x) (positiveWalk (σ.iter k i)) j = g.blockMap (x+step i) j
  rw [positive_cover_stop_count,map_add,Pi.add_apply]
  have e : g.blockMap (step i) j = (σ.mat^k) j i := by
    change ((σ.mat^k).mulVec (step i)) j = _
    rw [show (step i : Cover) = Pi.single i 1 by funext q; simp [step_apply,Pi.single_apply],
      Matrix.mulVec_single_one]
    rfl
  rw [e,σ.mat_pow_apply]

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

/-- The same occurrence word that fixes the Pisot displacement fixes
the actual ordered Wilson return. -/
theorem substitution_return_holonomy (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0)
    (k : ℕ) (U : CoverConfig SUtwo) (b : Cover) (w : Walk) :
    let g := substitutionMatrixRatio σ Λ det k
    travel (pullReturnField g.blockMap (substitutionReturnPath σ k) U) b w =
      travel U (g.blockMap b) (refineReturnWalk (substitutionReturnPath σ k) w) :=
  refine_return_travel _ _ (substitution_return_endpoint σ Λ det k) U b w

/-- At every depth the actual substitution word reflects periodic
return closure, including nonunit Pisot incidence matrices. -/
theorem substitution_return_is_closed_iff (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0)
    (k : ℕ) (b : Cover) (w : Walk) :
    let g := substitutionMatrixRatio σ Λ det k
    (stop (g.blockMap b) (refineReturnWalk (substitutionReturnPath σ k) w) : g.Fine) =
      (g.blockMap b : g.Fine) ↔ (stop b w : g.Coarse) = (b : g.Coarse) := by
  intro g
  rw [refine_return_stop g.blockMap _ (substitution_return_endpoint σ Λ det k)]
  change g.embed (stop b w : g.Coarse) = g.embed (b : g.Coarse) ↔ _
  exact g.embed_injective.eq_iff

/-- A gauge at the refined scale pulls back to the parent sites
without changing the actual occurrence order of the return. -/
theorem substitution_return_field_gauge (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0)
    (k : ℕ) (U : CoverConfig SUtwo) (q : Cover → SUtwo.El) :
    let g := substitutionMatrixRatio σ Λ det k
    pullReturnField g.blockMap (substitutionReturnPath σ k) (Lattice.gauge q U) =
      Lattice.gauge (q ∘ g.blockMap) (pullReturnField g.blockMap (substitutionReturnPath σ k) U) :=
  pull_return_gauge _ _ (substitution_return_endpoint σ Λ det k) U q

/-- The parent field read along the actual substitution words is
periodic on the original return lattice. -/
theorem substitution_return_field_periodic (Λ : AddSubgroup Cover) (det : σ.mat.det ≠ 0)
    (k : ℕ) (U : CoverConfig SUtwo) :
    let g := substitutionMatrixRatio σ Λ det k
    (∀ q ∈ g.fineΛ, ∀ x i, U (x+q,i) = U (x,i)) →
    ∀ q ∈ Λ, ∀ x i,
      pullReturnField g.blockMap (substitutionReturnPath σ k) U (x+q,i) =
        pullReturnField g.blockMap (substitutionReturnPath σ k) U (x,i) :=
  pull_matrix_return_field_periodic _ _ U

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
/-- The Pisot contracted-space estimate bounds the signed differences of
equal-count cuts in any two inflated finite words, uniformly in refinement depth. -/
theorem pisot_equal_count_prefix_bound {d : ℕ} (sigma : PisotSpec.Subst d)
    {beta : ℝ} {ell : Fin d → ℝ} (letter : Fin d)
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u v : List (Fin d)) m i, i ≤ (u.flatMap (sigma.iter m)).length →
      i ≤ (v.flatMap (sigma.iter m)).length →
      ∀ a, |((cut (u.flatMap (sigma.iter m)) i a -
        cut (v.flatMap (sigma.iter m)) i a : ℤ) : ℝ)| ≤ C*(u.length+v.length) := by
  classical
  obtain ⟨I, fI, H, θ, θ0, θ1, shrink, split⟩ := full_split sigma letter pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,_⟩ := contraction_data sigma H θ θ0 θ1 shrink
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    simpa using hB 0 m r i
  have wordB (w : List (Fin d)) (m i : ℕ) :
      ‖H (cut (w.flatMap (sigma.iter m)) i)‖ ≤ w.length * B := by
    induction w generalizing i with
    | nil => simp [cut, ab_nil]
    | cons a rest ih =>
      simp only [List.flatMap_cons, cut, List.take_append, ab_append, map_add]
      refine (norm_add_le _ _).trans ?_
      have h := add_le_add (cutB m a i) (ih (i - (sigma.iter m a).length))
      simp only [List.length_cons, Nat.cast_succ, add_mul, one_mul]
      exact h.trans_eq (add_comm _ _)
  obtain ⟨lam,W₁,φ₁,W₁0,hφ₁,split₁⟩ := split 1
  let roof := ∑ a : Fin d, ell a
  have cap (a : Fin d) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have gain (W : List (Fin d)) (i j : ℕ) (h : i+j ≤ W.length) :
      pos ell W (i+j) ≤ pos ell W i + j*roof := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, PisotSpec.pos_succ ell W _ (by omega : i+j < W.length)]
      have a := ih (by omega)
      have b := cap W[i+j]
      push_cast
      linarith
  have lam0 : 0 < lam := by
    by_contra! le
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₁*B+1)*roof/ell letter) pisot.2.1
    let W := sigma.iter m letter
    have s := split₁ (cut W W.length)
    rw [total_cut W _ le_rfl, ← pos_cut] at s
    have a := (abs_le.mp ((hφ₁ (cut W W.length)).trans
      (mul_le_mul_of_nonneg_left (cutB m letter W.length) W₁0))).2
    have p := pos_nonneg ell lengths.1 W W.length
    have up := gain W 0 W.length (by omega)
    rw [zero_add, PisotSpec.pos_zero, zero_add] at up
    have lw : pos ell W W.length = beta^m*ell letter := by
      rw [PisotSpec.Subst.pos_length]; exact sigma.len_iter lengths m letter
    have eq := (div_lt_iff₀ (lengths.1 letter)).mp hm
    rw [← lw] at eq
    have len : (W.length : ℝ) ≤ W₁*B := by
      have z : lam * pos ell W W.length ≤ 0 := mul_nonpos_of_nonpos_of_nonneg le p
      push_cast at s
      linarith
    have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
    nlinarith [mul_le_mul_of_nonneg_right len roof0.le]
  choose c W φ W0 hφ splitQ using split
  let K (a : Fin d) := W (Pi.single a 1) + |c (Pi.single a 1)/lam| * W₁
  have K0 (a) : 0 ≤ K a := add_nonneg (W0 _) (mul_nonneg (abs_nonneg _) W₁0)
  refine ⟨(∑ a, K a)*B, mul_nonneg (Finset.sum_nonneg fun a _ => K0 a) B0, ?_⟩
  intro u v m i hi hj a
  let A : ℝ := u.length*B+v.length*B
  have A0 : 0 ≤ A := by positivity
  let D := cut (u.flatMap (sigma.iter m)) i - cut (v.flatMap (sigma.iter m)) i
  change |(D a : ℝ)| ≤ _
  have z : ∑ b, (1 : Fin d → ℤ) b * D b = 0 := by
    change ∑ b, (1 : Fin d → ℤ) b * (cut (u.flatMap (sigma.iter m)) i -
      cut (v.flatMap (sigma.iter m)) i) b = 0
    rw [row_sub, total_cut _ _ hi, total_cut _ _ hj, sub_self]
  have LD : PisotSpec.NonunitReturnSeparation.observedLength ell D = -(φ₁ D)/lam := by
    have s := split₁ D
    rw [z] at s
    rw [eq_div_iff lam0.ne']
    push_cast at s
    linarith
  let q : Fin d → ℤ := Pi.single a 1
  have single : ∑ b, q b * D b = D a := by
    rw [Finset.sum_eq_single a]
    · simp [q]
    · intro b _ h
      simp [q, Pi.single_eq_of_ne h]
    · simp
  have obs := splitQ q D
  rw [single, LD] at obs
  have expr : (D a : ℝ) = φ q D - (c q/lam)*φ₁ D := by rw [obs]; ring
  have HD : ‖H D‖ ≤ A := by
    change ‖H (_ - _)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (wordB u m i) (wordB v m i))
  calc
    _ = |φ q D - (c q/lam)*φ₁ D| := by rw [expr]
    _ ≤ |φ q D| + |(c q/lam)*φ₁ D| := abs_sub _ _
    _ ≤ W q*‖H D‖ + |c q/lam| * (W₁*‖H D‖) := by
      rw [abs_mul]
      exact add_le_add (hφ _ _) (mul_le_mul_of_nonneg_left (hφ₁ _) (abs_nonneg _))
    _ = K a * ‖H D‖ := by dsimp [K,q]; ring
    _ ≤ K a * A := mul_le_mul_of_nonneg_left HD (K0 a)
    _ ≤ (∑ b, K b)*A := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun b _ => K0 b) (Finset.mem_univ a)) A0
    _ = _ := by dsimp [A]; ring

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

open scoped Quaternion in
open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Signed Pisot prefix cancellation pays for the entire ordered comparison
of two refined words. The field is constant in space, with one link per axis. -/
theorem pisot_wilson_exchange_coherent_bound (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (g : Axis → SUtwo.El) (b : Cover)
        (ε : ℝ), 0 ≤ ε → (∀ a, returnChord (g a) 1 ≤ ε) →
      returnChord (travel ((fun e => g e.2) : CoverConfig SUtwo) b
        (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1
        ≤ C * ε^2 * ((u++v).flatMap (sigma.iter m)).length := by
  classical
  obtain ⟨K,K0,hK⟩ := pisot_equal_count_prefix_bound sigma 0 pisot irreducible lengths
  let C : ℝ := K * ((u++v).length + (v++u).length)
  have C0 : 0 ≤ C := by positivity
  refine ⟨8*C, by positivity, ?_⟩
  intro m g b ε ε0 small
  let w := (u++v).flatMap (sigma.iter m)
  let z := (v++u).flatMap (sigma.iter m)
  let N := w.length
  have same : N = z.length := by
    simp only [N,w,z,List.flatMap_append,List.length_append]
    omega
  let q : Axis → ℍ[ℝ] := fun a => Orient.lift (g a)
  let s : ℕ → ℍ[ℝ] := fun j => q (w.getD j 0)
  let t : ℕ → ℍ[ℝ] := fun j => q (z.getD j 0)
  have qsmall (a) : ‖q a-1‖ ≤ ε := by
    simpa only [returnChord,lift_identity] using small a
  have hz (j) (hj : j ≤ N) : j ≤ z.length := same ▸ hj
  have signed (j) (hj : j ≤ N) :
      (∑ k ∈ Finset.range j, (s k-t k)) =
        ∑ a, ((cut w j a - cut z j a : ℤ) : ℝ) • (q a-1) := by
    have subtract : (∑ k ∈ Finset.range j, (s k-t k)) =
        (∑ k ∈ Finset.range j, (q (w.getD k 0)-1)) -
        (∑ k ∈ Finset.range j, (q (z.getD k 0)-1)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [s,t]
      abel
    rw [subtract, getD_sum_take w (fun a => q a-1) j hj,
      getD_sum_take z (fun a => q a-1) j (hz j hj), sum_ab_smul, sum_ab_smul,
      ← Finset.sum_sub_distrib]
    simp only [cut, Int.cast_sub, sub_smul]
  have pre (j) (hj : j ≤ N) : ‖∑ k ∈ Finset.range j,(s k-t k)‖ ≤ 4*C*ε := by
    rw [signed j hj]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ a : Axis, C*ε := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hK (u++v) (v++u) m j hj (hz j hj) a) (qsmall a) (norm_nonneg _) C0
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, Axis]; ring
  have terminal : (∑ k ∈ Finset.range N,(s k-t k)) = 0 := by
    rw [signed N le_rfl]
    have h : ab w = ab z := by
      simp only [w,z,List.flatMap_append,ab_append]
      exact add_comm _ _
    have wt : w.take N = w := List.take_of_length_le le_rfl
    have zt : z.take N = z := List.take_of_length_le (by omega)
    simp [cut,wt,zt,h]
  have cost : (∑ j ∈ Finset.range N,(‖s j-1‖+‖t j-1‖)) ≤ N*(2*ε) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, 2*ε := by
        apply Finset.sum_le_sum
        intro j _
        have h₁ := qsmall (w.getD j 0)
        have h₂ := qsmall (z.getD j 0)
        change ‖s j-1‖ ≤ ε at h₁
        change ‖t j-1‖ ≤ ε at h₂
        linarith
      _ = _ := by simp [nsmul_eq_mul]
  have bound := ordered_unit_products_le_signed_prefix s t N
    (fun _ _ => Orient.lift_norm _) (fun _ _ => Orient.lift_norm _) pre
  rw [terminal, norm_zero, zero_add, getD_product_take w q N le_rfl,
    getD_product_take z q N (hz N le_rfl), List.take_of_length_le (le_rfl : w.length ≤ N),
    List.take_of_length_le (by omega : z.length ≤ N)] at bound
  rw [substitution_word_exchange_refines, wilson_word_exchange_holonomy]
  let U : CoverConfig SUtwo := fun e => g e.2
  let W := travel U b (positiveWalk w)
  let Z := travel U b (positiveWalk z)
  change returnChord (travel U b (positiveWalk (u.flatMap (sigma.iter m) ++ v.flatMap (sigma.iter m))) *
      (travel U b (positiveWalk (v.flatMap (sigma.iter m) ++ u.flatMap (sigma.iter m))))⁻¹) 1 ≤ _
  simp only [← List.flatMap_append]
  change returnChord (W*Z⁻¹) 1 ≤ _
  rw [show (1 : SUtwo.El) = Z*Z⁻¹ by group, returnChord_right]
  unfold returnChord
  dsimp [W,Z,U]
  rw [cover_axis_word_lift, cover_axis_word_lift]
  exact bound.trans ((mul_le_mul_of_nonneg_left cost (by positivity)).trans_eq (by dsimp [N]; ring))

open scoped Quaternion in
open PisotSpec.Subst in
/-- The actual substituted exchange has a uniform geometric chord bound
in the coherent small-link field. It uses the Perron root to scale time and
the contracted Pisot coordinates to bound the ordered comparison. -/
theorem pisot_wilson_exchange_coherent_decay (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis)
    (A : Axis → ℍ[ℝ]) (imag : ∀ i, (A i).re = 0) :
    let g (m : ℕ) (i : Axis) :=
      imaginaryWilsonLink ((beta^m)⁻¹ • A i)
        (by simp [imag i])
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (b : Cover),
      returnChord (travel ((fun e => g m e.2) : CoverConfig SUtwo) b
        (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1
        ≤ K * (beta^m)⁻¹ := by
  dsimp only
  obtain ⟨C,C0,hC⟩ := pisot_wilson_exchange_coherent_bound sigma pisot irreducible lengths u v
  let L : ℝ := ∑ a, (ell a)⁻¹
  let R : ℝ := ∑ a, ‖A a‖
  have L0 : 0 ≤ L := Finset.sum_nonneg (fun a _ => inv_nonneg.mpr (lengths.1 a).le)
  have R0 : 0 ≤ R := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have lower (a : Axis) : 1 ≤ L*ell a := by
    have h : (ell a)⁻¹ ≤ L := Finset.single_le_sum
      (fun b _ => inv_nonneg.mpr (lengths.1 b).le) (Finset.mem_univ a)
    have h' := mul_le_mul_of_nonneg_right h (lengths.1 a).le
    rwa [inv_mul_cancel₀ (lengths.1 a).ne'] at h'
  have count (w : List Axis) : (w.length : ℝ) ≤ L * len ell w := by
    induction w with
    | nil => simp [len]
    | cons a w ih =>
      simp only [List.length_cons, Nat.cast_succ, len, List.map_cons, List.sum_cons]
      change (w.length : ℝ)+1 ≤ L*(ell a+len ell w)
      linarith [lower a]
  have source0 : 0 ≤ len ell (u++v) := by
    unfold len
    apply List.sum_nonneg
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact (lengths.1 a).le
  refine ⟨C*R^2*L*len ell (u++v), by positivity, ?_⟩
  intro m b
  have pos : 0 < beta^m := pow_pos (zero_lt_one.trans pisot.2.1) _
  have small (i : Axis) :
      returnChord (imaginaryWilsonLink ((beta^m)⁻¹ • A i) (by simp [imag i])) 1
      ≤ R*(beta^m)⁻¹ := by
    refine (imaginaryWilsonLink_chord_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr pos.le), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => norm_nonneg (A j)) (Finset.mem_univ i)) (inv_nonneg.mpr pos.le)
  refine (hC m _ b _ (mul_nonneg R0 (inv_nonneg.mpr pos.le)) small).trans ?_
  refine (mul_le_mul_of_nonneg_left (count ((u++v).flatMap (sigma.iter m))) (by positivity)).trans_eq ?_
  rw [len_flatMap ell (sigma.iter m) (beta^m) (sigma.len_iter lengths m)]
  field_simp [pos.ne']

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

open PisotSpec.Subst PisotSpec.TileChains PisotSpec.NoRealTrap in
/-- Apply the exact Pisot closed-chain theorem to the native ordered
read. The link field may vary arbitrarily from site to site and from
level to level within the stated chord scale. -/
theorem pisot_closed_exchange_wilson_decay (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover)
    {H : ℝ} (H0 : 0 ≤ H) :
    ∀ δ : ℝ, 0 < δ → ∃ K, ∀ m ≥ K, ∀ U : CoverConfig SUtwo,
      (∀ e, returnChord (U e) 1 ≤ H*(beta^m)⁻¹) →
      returnChord (travel U ((sigma.mat^m).mulVec b)
        (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1 ≤ δ := by
  have closed := (pisot_wilson_word_exchange_closed b u v).1
  have slow := every_closed_slow (sigma := sigma) (by decide : 2 ≤ 4)
    pisot irreducible lengths _ closed
  intro δ δ0
  obtain ⟨K,hK⟩ := slow (δ/(2*(H+1))) (div_pos δ0 (by positivity))
  refine ⟨K,?_⟩
  intro m hm U small
  have power : 0 < beta^m := pow_pos (zero_lt_one.trans pisot.2.1) _
  let w := (u++v).flatMap (sigma.iter m)
  let z := (v++u).flatMap (sigma.iter m)
  let c := (sigma.mat^m).mulVec b
  have same : w.length = z.length := by
    simp only [w,z,List.flatMap_append,List.length_append]
    omega
  have h := wilson_ordered_read_le_signed_tile_count U c w z same
    (H*(beta^m)⁻¹) (mul_nonneg H0 (inv_nonneg.mpr power.le)) small
  have budget := hK m hm
  rw [infl_sub,infl_chain,infl_chain] at budget
  rw [substitution_word_exchange_refines,wilson_word_exchange_holonomy]
  simp only [← List.flatMap_append]
  let X := travel U c (positiveWalk w)
  let Y := travel U c (positiveWalk z)
  change returnChord (X*Y⁻¹) 1 ≤ δ
  rw [show (1 : SUtwo.El) = Y*Y⁻¹ by group,returnChord_right]
  refine h.trans (le_trans (mul_le_mul_of_nonneg_left budget (by positivity)) ?_)
  calc
    2*(H*(beta^m)⁻¹)*(δ/(2*(H+1))*beta^m) = δ*(H/(H+1)) := by
      field_simp [power.ne',show H+1 ≠ 0 by positivity]
    _ ≤ δ*1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < H+1)).mpr
      (by linarith)) δ0.le
    _ = δ := mul_one _

/-- The link scale can be verified in a common gauge on the cover.
The resulting bound is on the gauge-invariant closed return chord. -/
theorem pisot_closed_exchange_wilson_decay_in_gauge (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover)
    {H : ℝ} (H0 : 0 ≤ H) :
    ∀ δ : ℝ, 0 < δ → ∃ K, ∀ m ≥ K, ∀ U : CoverConfig SUtwo,
      (∃ q : Cover → SUtwo.El,
        ∀ e, returnChord (Lattice.gauge q U e) 1 ≤ H*(beta^m)⁻¹) →
      returnChord (travel U ((sigma.mat^m).mulVec b)
        (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1 ≤ δ := by
  intro δ δ0
  obtain ⟨K,hK⟩ := pisot_closed_exchange_wilson_decay sigma pisot irreducible lengths u v b H0 δ δ0
  refine ⟨K,?_⟩
  intro m hm U ⟨q,hq⟩
  have h := hK m hm (Lattice.gauge q U) hq
  let c := (sigma.mat^m).mulVec b
  let walk := refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v)
  have ends : stop c walk = c := by
    dsimp [walk]
    rw [substitution_word_exchange_refines]
    exact (pisot_wilson_word_exchange_closed c _ _).2
  change returnChord (travel (Lattice.gauge q U) c walk) 1 ≤ δ at h
  rw [travel_gauge,ends] at h
  let x := travel U c walk
  change returnChord (q c * x * (q c)⁻¹) 1 ≤ δ at h
  rw [show (1 : SUtwo.El) = q c * 1 * (q c)⁻¹ by group,
    returnChord_right,returnChord_left] at h
  exact h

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

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains PisotSpec.NoRealTrap in
private theorem pisot_refined_exchange_strip_budget (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ K B : ℕ, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      (∀ i ≤ w.length, ∀ a, |cut z i a-cut w i a| ≤ (B:ℤ)) ∧
        ((8*B+2 : ℕ):ℝ)^2 * nrm (chain w c-chain z c) ≤ ε*beta^m := by
  classical
  obtain ⟨D,D0,hD⟩ := pisot_equal_count_prefix_bound sigma 0 pisot irreducible lengths
  obtain ⟨B,hB⟩ := exists_nat_ge (D*(u.length+v.length))
  let C : ℝ := ((8*B+2 : ℕ) : ℝ)^2
  have C0 : 0 < C := by dsimp [C]; positivity
  have closed : bd (chain u b-chain v b) = 0 := by
    rw [bd_sub,bd_chain,bd_chain,balanced,sub_self]
  have slow := every_closed_slow (sigma := sigma) (by decide : 2 ≤ 4)
    pisot irreducible lengths _ closed
  intro ε ε0
  obtain ⟨K,hK⟩ := slow (ε/C) (div_pos ε0 C0)
  refine ⟨K,B,?_⟩
  intro m hm
  let w := u.flatMap (sigma.iter m)
  let z := v.flatMap (sigma.iter m)
  let c := (sigma.mat^m).mulVec b
  have same := refined_words_length_eq sigma u v balanced m
  have width (i) (hi : i ≤ w.length) (a : Axis) : |cut z i a - cut w i a| ≤ (B : ℤ) := by
    have h := (hD u v m i hi (same ▸ hi) a).trans hB
    rw [← Int.cast_abs] at h
    exact_mod_cast (show ((|cut z i a - cut w i a| : ℤ) : ℝ) ≤ B by
      rw [abs_sub_comm]
      exact h)
  refine ⟨width,?_⟩
  have h := hK m hm
  rw [infl_sub,infl_chain,infl_chain] at h
  exact (mul_le_mul_of_nonneg_left h C0.le).trans_eq (by field_simp [C0.ne'])

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains in
/-- A fixed Pisot return gives uniformly short local fillings in the
same rail gauge at every refinement. A shared occurrence has no
filling, and the number of other occurrences is sub-Perron. -/
theorem pisot_refined_exchange_local_gauge_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v) :
    ∃ D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ cells : Fin w.length → List (Cover × Step × Step),
        ((Finset.univ.filter fun i : Fin w.length =>
          exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card : ℝ) ≤ ε*beta^m ∧
        (∀ i, (cells i).length ≤
          if exchangeOccurrence c w i ≠ exchangeOccurrence c z i then D else 0) ∧
        ∀ U : CoverConfig SUtwo, let q := wilsonStripFrame U c w
          ∀ i : Fin w.length,
            Lattice.gauge q U ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) = 1 ∧
            returnChord (Lattice.gauge q U ((exchangeOccurrence c z i).2,(exchangeOccurrence c z i).1)) 1 ≤
              ((cells i).map fun p => returnChord (travel U p.1 (signedReturnPlaquette p.2.1 p.2.2)) 1).sum := by
  classical
  obtain ⟨A,A0,prefixCap⟩ := pisot_equal_count_prefix_bound sigma 0 pisot irreducible lengths
  obtain ⟨B,cap⟩ := exists_nat_ge (A*(u.length+v.length))
  refine ⟨(8*B+2)^2,fun ε ε0 => ?_⟩
  obtain ⟨K,BudgetWidth,budget⟩ := pisot_refined_exchange_strip_budget sigma pisot irreducible lengths u v b
    balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  intro w z c
  have same : w.length = z.length := refined_words_length_eq sigma u v balanced m
  have width (i) (hi : i ≤ w.length) (d : Axis) : |cut z i d-cut w i d| ≤ (B:ℤ) := by
    have h := (prefixCap u v m i hi (same ▸ hi) d).trans cap
    rw [← Int.cast_abs] at h
    exact_mod_cast (show ((|cut z i d-cut w i d| : ℤ) : ℝ) ≤ B by
      rw [abs_sub_comm]
      exact h)
  obtain ⟨cells,len,_,paid⟩ := wilson_exchange_strip_canonical_receipts c w z same B width
  refine ⟨cells,?_,len,paid⟩
  have count := exchange_unmatched_count_le_signed_tiles c w z same
  have card : (Finset.univ.filter fun i : Fin w.length =>
      exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card =
      ((Finset.range w.length).filter fun i =>
        exchangeOccurrence c w i ≠ exchangeOccurrence c z i).card := by
    have h := Fin.sum_univ_eq_sum_range (fun i => if
      exchangeOccurrence c w i ≠ exchangeOccurrence c z i then (1:ℕ) else 0) w.length
    rw [← Finset.sum_filter,← Finset.sum_filter] at h
    simpa using h
  rw [card]
  obtain ⟨_,pay⟩ := budget m hm
  have nonneg : (0:ℝ) ≤ nrm (chain w c - chain z c) := nrm_nonneg _
  have coefficient : (1:ℝ) ≤ ((8*BudgetWidth+2:ℕ):ℝ)^2 := by
    have positive : (0:ℕ) < (8*BudgetWidth+2)^2 := by positivity
    have h : 1 ≤ ((8*BudgetWidth+2:ℕ)^2) := positive
    exact_mod_cast h
  exact count.trans ((le_mul_of_one_le_left nonneg coefficient).trans pay)

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains PisotSpec.NoRealTrap in
/-- The complete exchange has an o(Perron growth) list of Wilson
plaquettes. Both its width and the number of paid cuts come from the
Pisot proof. No common gauge or small-link condition is needed. -/
theorem pisot_refined_exchange_chord_budget (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      ∃ cells : List (Cover × Step × Step), (cells.length : ℝ) ≤ ε*beta^m ∧
        ∀ U : CoverConfig SUtwo,
          returnChord (travel U ((sigma.mat^m).mulVec b)
            (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1 ≤
          (cells.map fun c =>
            returnChord (travel U (signedPlaquetteCorner c.1 c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir)) 1).sum := by
  intro ε ε0
  have balanced : ab (u++v) = ab (v++u) := by rw [ab_append,ab_append,add_comm]
  obtain ⟨K,B,geometry⟩ := pisot_refined_exchange_strip_budget sigma pisot irreducible
    lengths (u++v) (v++u) b balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  let w := (u++v).flatMap (sigma.iter m)
  let z := (v++u).flatMap (sigma.iter m)
  let c := (sigma.mat^m).mulVec b
  have same : w.length = z.length := by
    simp only [w,z,List.flatMap_append,List.length_append]
    omega
  obtain ⟨width,count⟩ := geometry m hm
  have terminal : ab w = ab z := by
    simp only [w,z,List.flatMap_append,ab_append]
    exact add_comm _ _
  obtain ⟨cells,cap,pay⟩ := wilson_exchange_strip_receipts c w z same terminal B width
  refine ⟨cells,cap.trans count,?_⟩
  intro U
  have h := pay U
  rw [substitution_word_exchange_refines,wilson_word_exchange_holonomy]
  simp only [← List.flatMap_append]
  let X := travel U c (positiveWalk w)
  let Y := travel U c (positiveWalk z)
  change returnChord (X*Y⁻¹) 1 ≤ _
  have compare : returnChord (X*Y⁻¹) 1 = returnChord X Y := by
    rw [show (1 : SUtwo.El) = Y*Y⁻¹ by group,returnChord_right]
  rw [compare]
  have sameChord (r : Cover × Step × Step) :
      returnChord (travel U r.1 (signedReturnPlaquette r.2.1 r.2.2)) 1 =
      returnChord (travel U (signedPlaquetteCorner r.1 r.2.1 r.2.2)
        (square r.2.1.dir r.2.2.dir)) 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change returnChord _ 1 ^ 2 = returnChord _ 1 ^ 2
    rw [return_chord_identity_sq,return_chord_identity_sq,signed_plaquette_price]
  simpa only [sameChord] using h

open PisotSpec.Subst in
private theorem pisot_refined_exchange_edge_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ receipts : Edge Cover → List (Cover × Axis × Axis),
        (∀ E : List (Edge Cover), (E.filter fun e => !(receipts e).isEmpty).Nodup →
          ((E.flatMap receipts).length : ℝ) ≤ ε*beta^m) ∧
        ∀ (U : CoverConfig SUtwo) (e : Edge Cover),
          (∃ i : Fin w.length, e = ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) ∨
            e = ((exchangeOccurrence c z i).2,(exchangeOccurrence c z i).1)) →
          returnChord (Lattice.gauge (wilsonStripFrame U c w) U e) 1 ≤
            ((receipts e).map fun r => returnChord (travel U r.1 (square r.2.1 r.2.2)) 1).sum := by
  intro ε ε0
  obtain ⟨K,B,geometry⟩ := pisot_refined_exchange_strip_budget sigma pisot irreducible lengths u v b balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  let w := u.flatMap (sigma.iter m)
  let z := v.flatMap (sigma.iter m)
  let c := (sigma.mat^m).mulVec b
  have same := refined_words_length_eq sigma u v balanced m
  obtain ⟨width,count⟩ := geometry m hm
  obtain ⟨R,cap,pay⟩ := wilson_exchange_strip_edge_receipts c w z same B width
  let toSquare (r : Cover × Step × Step) :=
    (signedPlaquetteCorner r.1 r.2.1 r.2.2,r.2.1.dir,r.2.2.dir)
  refine ⟨fun e => (R e).map toSquare,?_,?_⟩
  · intro E distinct
    rw [← List.map_flatMap,List.length_map]
    have h : (E.filter fun e => !(R e).isEmpty).Nodup := by simpa only [List.isEmpty_map] using distinct
    exact (cap E h).trans count
  intro U e covered
  have value (r : Cover × Step × Step) :
      returnChord (travel U r.1 (signedReturnPlaquette r.2.1 r.2.2)) 1 =
        returnChord (travel U (toSquare r).1 (square (toSquare r).2.1 (toSquare r).2.2)) 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change returnChord (travel U r.1 (signedReturnPlaquette r.2.1 r.2.2)) 1 ^ 2 =
      returnChord (travel U (signedPlaquetteCorner r.1 r.2.1 r.2.2)
        (square r.2.1.dir r.2.2.dir)) 1 ^ 2
    rw [return_chord_identity_sq,return_chord_identity_sq,signed_plaquette_price]
  simpa only [List.map_map,Function.comp_def,← value] using pay U e covered


open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The Pisot strip estimate applies simultaneously to all fine closed
walks carried on the two refined rails, including loops between new
contacts. Their receipts are drawn from one sub-Perron budget. -/
theorem pisot_refined_exchange_covered_walk_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) (balanced : ab u = ab v) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z := v.flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ receipts : Edge Cover → List (Cover × Axis × Axis),
        (∀ E : List (Edge Cover), (E.filter fun e => !(receipts e).isEmpty).Nodup →
          ((E.flatMap receipts).length : ℝ) ≤ ε*beta^m) ∧
        ∀ x : Cover, ∀ p : Walk, stop x p = x →
          (∀ e ∈ coverReturnReadLinks x p, ∃ i : Fin w.length,
            e = ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) ∨
            e = ((exchangeOccurrence c z i).2,(exchangeOccurrence c z i).1)) →
          ∀ U : CoverConfig SUtwo,
            returnChord (travel U x p) 1 ≤
              (((coverReturnReadLinks x p).flatMap receipts).map
                fun r => returnChord (travel U r.1 (square r.2.1 r.2.2)) 1).sum := by
  intro ε ε0
  obtain ⟨K,levels⟩ := pisot_refined_exchange_edge_receipts sigma pisot irreducible lengths u v b balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨R,cap,pay⟩ := levels m hm
  refine ⟨R,cap,fun x p closed covered U => ?_⟩
  exact cover_return_chord_le_receipts U
    (wilsonStripFrame U ((sigma.mat^m).mulVec b) (u.flatMap (sigma.iter m))) x p closed R _
    (fun e he => pay U e (covered e he))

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

open PisotSpec.Subst in
/-- A finite family of refined routes with a common displacement uses
the same reference frame. One sub-Perron budget pays for all their
intersections and all closed walks that switch between the routes. -/
theorem pisot_refined_family_covered_walk_receipts {J : Type*} [Fintype J]
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    (u : List Axis) (words : J → List Axis) (b : Cover) (balanced : ∀ j, ab u = ab (words j)) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z (j : J) := (words j).flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec b
      ∃ receipts : Edge Cover → List (Cover × Axis × Axis),
        (∀ E : List (Edge Cover), (E.filter fun e => !(receipts e).isEmpty).Nodup →
          ((E.flatMap receipts).length : ℝ) ≤ ε*beta^m) ∧
        ∀ x : Cover, ∀ p : Walk, stop x p = x →
          (∀ e ∈ coverReturnReadLinks x p, ∃ j : J, ∃ i : Fin w.length,
            e = ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1) ∨
            e = ((exchangeOccurrence c (z j) i).2,(exchangeOccurrence c (z j) i).1)) →
          ∀ U : CoverConfig SUtwo,
            returnChord (travel U x p) 1 ≤
              (((coverReturnReadLinks x p).flatMap receipts).map
                fun r => returnChord (travel U r.1 (square r.2.1 r.2.2)) 1).sum := by
  classical
  intro ε ε0
  let δ := ε/((Fintype.card J : ℝ)+1)
  have δ0 : 0 < δ := div_pos ε0 (by positivity)
  choose K depth using fun j =>
    pisot_refined_exchange_edge_receipts sigma pisot irreducible lengths u (words j) b (balanced j) δ δ0
  refine ⟨Finset.univ.sup K,fun m hm => ?_⟩
  have ready (j : J) : K j ≤ m := (Finset.le_sup (Finset.mem_univ j)).trans hm
  choose part cap pay using fun j => depth j m (ready j)
  let R (e : Edge Cover) := (Finset.univ : Finset J).toList.flatMap (fun j => part j e)
  refine ⟨R,?_ ,?_⟩
  · intro E distinct
    rw [show ((E.flatMap R).length : ℝ) = ∑ j : J, ((E.flatMap (part j)).length : ℝ) by
      exact_mod_cast receipt_family_length part E]
    have mass : (Fintype.card J : ℝ)*δ ≤ ε := by
      have h := (div_mul_cancel₀ ε (show (Fintype.card J : ℝ)+1 ≠ 0 by positivity))
      change δ*((Fintype.card J : ℝ)+1) = ε at h
      nlinarith only [h,δ0]
    calc
      _ ≤ ∑ _ : J,δ*beta^m := Finset.sum_le_sum fun j _ =>
        cap j E (receipt_family_filtered_nodup part E distinct j)
      _ = ((Fintype.card J : ℝ)*δ)*beta^m := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right mass (pow_nonneg (zero_lt_one.trans pisot.2.1).le _)
  intro x p closed covered U
  let f (r : Cover × Axis × Axis) := returnChord (travel U r.1 (square r.2.1 r.2.2)) 1
  refine cover_return_chord_le_receipts U
    (wilsonStripFrame U ((sigma.mat^m).mulVec b) (u.flatMap (sigma.iter m))) x p closed R f ?_
  intro e he
  obtain ⟨j,i,hi⟩ := covered e he
  rw [show ((R e).map f).sum = ∑ j : J, ((part j e).map f).sum from
    receipt_families_sum (fun j => part j e) f]
  refine (pay j U e ⟨i,hi⟩).trans (Finset.single_le_sum
    (f := fun k => ((part k e).map f).sum) (fun k _ => ?_) (Finset.mem_univ j))
  apply List.sum_nonneg
  intro c hc
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hc
  exact norm_nonneg _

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

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains PisotSpec.NoRealTrap in
/-- The slow signed chains leave a common physical edge in every
family window with positive Perron-normalized size. -/
theorem pisot_refined_family_common_layers {J : Type*} [Fintype J]
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u : List Axis) (words : J → List Axis) (o : Cover)
    (balanced : ∀ j, ab u = ab (words j)) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let w := u.flatMap (sigma.iter m)
      let z (j : J) := (words j).flatMap (sigma.iter m)
      let c := (sigma.mat^m).mulVec o
      ∀ A : Finset ℕ, A ⊆ Finset.range w.length → ε*beta^m < (A.card:ℝ) →
        ∃ i ∈ A, ∀ j, exchangeOccurrence c w i = exchangeOccurrence c (z j) i := by
  classical
  intro ε ε0
  let δ := ε/((Fintype.card J : ℝ)+1)
  have δ0 : 0 < δ := div_pos ε0 (by positivity)
  have slow (j : J) : Slow sigma beta (chain u o-chain (words j) o) := by
    apply every_closed_slow (by decide : 2 ≤ 4) pisot irreducible lengths
    rw [bd_sub,bd_chain,bd_chain,balanced j,sub_self]
  choose K hK using fun j => slow j δ δ0
  refine ⟨Finset.univ.sup K,fun m hm => ?_⟩
  intro w z c A within enough
  let bad (j : J) := (Finset.range w.length).filter fun i =>
    exchangeOccurrence c w i ≠ exchangeOccurrence c (z j) i
  let all := Finset.univ.biUnion bad
  have each (j : J) : ((bad j).card : ℝ) ≤ δ*beta^m := by
    have len := refined_words_length_eq sigma u (words j) (balanced j) m
    have h := hK j m ((Finset.le_sup (Finset.mem_univ j)).trans hm)
    rw [infl_sub,infl_chain,infl_chain] at h
    exact (exchange_unmatched_count_le_signed_tiles c w (z j) len).trans h
  have total : (all.card : ℝ) ≤ ε*beta^m := by
    have cards := (Finset.card_biUnion_le (s := Finset.univ) (t := bad))
    have hδ : (Fintype.card J : ℝ)*δ ≤ ε := by
      have exactδ := div_mul_cancel₀ ε (show (Fintype.card J : ℝ)+1 ≠ 0 by positivity)
      change δ*((Fintype.card J : ℝ)+1) = ε at exactδ
      nlinarith only [δ0,exactδ]
    calc
      (all.card : ℝ) ≤ ∑ j : J, ((bad j).card : ℝ) := by exact_mod_cast cards
      _ ≤ ∑ _ : J, δ*beta^m := Finset.sum_le_sum fun j _ => each j
      _ = ((Fintype.card J : ℝ)*δ)*beta^m := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ (pow_nonneg (zero_lt_one.trans pisot.2.1).le _)
  obtain ⟨i,hi,free⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Nat.cast_lt.mp (total.trans_lt enough))
  refine ⟨i,hi,fun j => ?_⟩
  by_contra ne
  exact free (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨within hi,ne⟩⟩)

open PisotSpec.Subst in
private theorem pisot_iter_direction_growth
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (direction : Axis) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ m ≥ k, ∀ i : Axis,
      ε*beta^m < ((sigma.iter m i).count direction:ℝ) := by
  classical
  have det : sigma.mat.det ≠ 0 := by
    intro zero
    let p := (sigma.mat.map (Int.castRingHom ℚ)).charpoly
    have coeff : sigma.mat.charpoly.coeff 0 = 0 := by
      rw [Matrix.det_eq_sign_charpoly_coeff] at zero
      exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (by norm_num))
    have p0 : p.coeff 0 = 0 := by
      simp [p,Matrix.charpoly_map,Polynomial.coeff_map,coeff]
    have assoc := Polynomial.irreducible_X.associated_of_dvd irr (Polynomial.X_dvd_iff.mpr p0)
    have degree := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated assoc)
    simp [Matrix.charpoly_natDegree_eq_dim] at degree
  have prim := sigma.mat_isPrimitive (by simpa only [Matrix.charpoly_map] using irr) det pisot
  obtain ⟨k,occurs⟩ := sigma.iter_mem_of_isPrimitive prim
  obtain ⟨a,_,minimum⟩ := Finset.exists_min_image (Finset.univ : Finset Axis) ell Finset.univ_nonempty
  let roof := ∑ i : Axis, ell i
  have roofBound (i : Axis) : ell i ≤ roof :=
    Finset.single_le_sum (fun j _ => (lengths.1 j).le) (Finset.mem_univ i)
  have roof0 : 0 < roof := (lengths.1 a).trans_le (roofBound a)
  have beta0 : 0 < beta := zero_lt_one.trans pisot.2.1
  let ε := ell a/(2*roof*beta^k)
  have ε0 : 0 < ε := div_pos (lengths.1 a) (by positivity)
  have count (w : List Axis) : w.length ≤ (w.flatMap (sigma.iter k)).count direction := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.flatMap_cons,List.count_append,List.length_cons]
      have one : 1 ≤ (sigma.iter k i).count direction := (List.count_pos_iff.mpr (occurs direction i))
      omega
  refine ⟨ε,ε0,k,fun m hm i => ?_⟩
  let r := m-k
  have mk : r+k = m := Nat.sub_add_cancel hm
  have many : ((sigma.iter r i).length:ℝ) ≤ ((sigma.iter m i).count direction:ℝ) := by
    have h := count (sigma.iter r i)
    rw [← sigma.iter_add,mk] at h
    exact_mod_cast h
  have scaled := sigma.len_iter lengths r i
  have cap : len ell (sigma.iter r i) ≤ ((sigma.iter r i).length:ℝ)*roof := by
    let q := sigma.iter r i
    unfold len
    exact (List.sum_le_sum (l := q) (g := fun _ => roof) (fun b _ => roofBound b)).trans_eq
      (by simp [q,nsmul_eq_mul])
  have half : ε*beta^m*roof = (ell a/2)*beta^r := by
    rw [← mk,pow_add]
    unfold ε
    field_simp [roof0.ne',(pow_pos beta0 k).ne']
  have h := mul_le_mul_of_nonneg_right (minimum i (Finset.mem_univ i)) (pow_nonneg beta0.le r)
  have small := mul_lt_mul_of_pos_right (show ell a/2 < ell a by linarith [lengths.1 a]) (pow_pos beta0 r)
  refine ((mul_lt_mul_iff_of_pos_right roof0).mp ?_).trans_le many
  rw [half]
  linarith only [h,small,scaled,cap]

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- One reference rail serves an entire finite chart. Every actual
descendant edge lies within a bounded equal-index prefix width, and
the whole roster outside the reference rail has sub-Perron size. -/
theorem pisot_refined_chart_sparse_off_reference
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover)) :
    ∃ (o : Cover) (u : List Axis) (r : ℕ), ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      let c := (sigma.mat^m).mulVec o
      let w := u.flatMap (sigma.iter m)
      let P := Finset.univ.image fun (i : Fin w.length) =>
        ((exchangeOccurrence c w i).2,(exchangeOccurrence c w i).1)
      ((pisotRefinedCoverEdges sigma m E \ P).card:ℝ) ≤ ε*beta^m ∧
      ∀ e ∈ pisotRefinedCoverEdges sigma m E, ∃ i : Fin w.length,
        ∀ d : Axis, |e.1 d-(c+cut w i) d| ≤ (r:ℤ) := by
  classical
  obtain ⟨o,u,words,balanced,complete⟩ := cover_edges_complete_balanced E
  obtain ⟨A,A0,width⟩ := pisot_equal_count_prefix_bound sigma 0 pisot irreducible lengths
  let L := (Finset.univ : Finset E).sup fun j => (words j).length
  obtain ⟨r,cap⟩ := exists_nat_ge (A*(L+u.length))
  refine ⟨o,u,r,fun ε ε0 => ?_⟩
  let δ := ε/((Fintype.card E : ℝ)+1)
  have δ0 : 0 < δ := div_pos ε0 (by positivity)
  obtain ⟨K,layers⟩ := pisot_refined_family_common_layers sigma pisot irreducible lengths
    u words o balanced δ δ0
  refine ⟨K,fun m hm => ?_⟩
  intro c w P
  let z (j : E) := (words j).flatMap (sigma.iter m)
  let edge (v : List Axis) (i : ℕ) := ((exchangeOccurrence c v i).2,(exchangeOccurrence c v i).1)
  let bad := (Finset.range w.length).filter fun i =>
    ∃ j : E, exchangeOccurrence c w i ≠ exchangeOccurrence c (z j) i
  have small : (bad.card:ℝ) ≤ δ*beta^m := by
    by_contra! many
    obtain ⟨i,hi,all⟩ := layers m hm bad (Finset.filter_subset _ _) many
    obtain ⟨j,ne⟩ := (Finset.mem_filter.mp hi).2
    exact ne (all j)
  have owner (e : Edge Cover) (he : e ∈ pisotRefinedCoverEdges sigma m E) :
      ∃ (j : E) (i : Fin w.length), e = edge (z j) i := by
    obtain ⟨l,hl,read⟩ := Finset.mem_biUnion.mp he
    let j : E := ⟨l,hl⟩
    obtain ⟨pre,post,word,base⟩ := complete j
    obtain ⟨i,eq⟩ := cover_refined_edge_is_completed_read sigma m o l (words j) pre post word base
      e (List.mem_toFinset.mp read)
    have len : w.length = (z j).length := refined_words_length_eq sigma u (words j) (balanced j) m
    exact ⟨j,⟨i.val,len.symm ▸ i.isLt⟩,eq⟩
  let R (j : E) := bad.image (edge (z j))
  refine ⟨?_,fun e he => ?_⟩
  · have sub : pisotRefinedCoverEdges sigma m E \ P ⊆ (Finset.univ : Finset E).biUnion R := by
      intro e he
      obtain ⟨inChart,off⟩ := Finset.mem_sdiff.mp he
      obtain ⟨j,i,eq⟩ := owner e inChart
      refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,?_ ,eq.symm⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt,j,?_⟩
      intro h
      apply off
      apply Finset.mem_image.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      rw [eq]
      exact congrArg (fun v => (v.2,v.1)) h
    have c₁ : (((pisotRefinedCoverEdges sigma m E \ P).card:ℕ):ℝ) ≤
        ((Finset.univ : Finset E).biUnion R).card := by exact_mod_cast Finset.card_le_card sub
    have c₂ : (((Finset.univ : Finset E).biUnion R).card:ℝ) ≤
        ∑ j : E, ((R j).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le (s := Finset.univ) (t := R)
    have c₃ (j : E) : ((R j).card:ℝ) ≤ δ*beta^m :=
      (Nat.cast_le.mpr Finset.card_image_le).trans small
    have c₄ : (Fintype.card E:ℝ)*δ ≤ ε := by
      have h := div_mul_cancel₀ ε (show (Fintype.card E:ℝ)+1 ≠ 0 by positivity)
      change δ*((Fintype.card E:ℝ)+1) = ε at h
      nlinarith only [h,δ0]
    calc
      _ ≤ _ := c₁.trans c₂
      _ ≤ ∑ _ : E, δ*beta^m := Finset.sum_le_sum fun j _ => c₃ j
      _ = ((Fintype.card E:ℝ)*δ)*beta^m := by simp [nsmul_eq_mul,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right c₄ (pow_nonneg (zero_lt_one.trans pisot.2.1).le _)
  · obtain ⟨j,i,eq⟩ := owner e he
    refine ⟨i,fun d => ?_⟩
    have len : w.length = (z j).length := refined_words_length_eq sigma u (words j) (balanced j) m
    have raw := width (words j) u m i (len ▸ i.isLt.le) i.isLt.le d
    have wj : (words j).length ≤ L := Finset.le_sup (f := fun j => (words j).length) (Finset.mem_univ j)
    have wjR : ((words j).length:ℝ) ≤ L := by exact_mod_cast wj
    have upper := (raw.trans (mul_le_mul_of_nonneg_left (add_le_add_left wjR _) A0)).trans cap
    rw [eq]
    change |c d+cut (z j) i d-(c d+cut w i d)| ≤ (r:ℤ)
    rw [show c d+cut (z j) i d-(c d+cut w i d) = cut (z j) i d-cut w i d by ring]
    rw [← Int.cast_abs] at upper
    exact_mod_cast upper

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- Each original edge has a positive Perron-normalized number of
literal common sections in the prescribed direction. -/
theorem pisot_refined_chart_common_section_density
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover)) (direction : Axis) :
    ∃ (o : Cover) (δ : ℝ), 0 < δ ∧ ∃ K : ℕ, ∀ m ≥ K,
      let c := (sigma.mat^m).mulVec o
      ∀ l ∈ E, ∃ P : Finset (Edge Cover), δ*beta^m < (P.card:ℝ) ∧
        ∀ e ∈ P, e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
          (substitutionReturnPath sigma m l.2) ∧ e.2 = direction ∧
          ∀ d ∈ pisotRefinedCoverEdges sigma m E, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e := by
  classical
  obtain ⟨o,u,words,balanced,complete⟩ := cover_edges_complete_balanced E
  obtain ⟨ε,eps0,k,growth⟩ := pisot_iter_direction_growth sigma pisot irreducible lengths direction
  let δ := ε/2
  have δ0 : 0 < δ := div_pos eps0 two_pos
  obtain ⟨K,layers⟩ := pisot_refined_family_common_layers sigma pisot irreducible lengths u words o balanced δ δ0
  refine ⟨o,δ,δ0,max K k,fun m hm => ?_⟩
  have hk0 := (le_max_right K k).trans hm
  have hk1 := (le_max_left K k).trans hm
  intro c l hl
  let w := u.flatMap (sigma.iter m)
  let z (j : E) := (words j).flatMap (sigma.iter m)
  let L := coverReturnReadLinks ((sigma.mat^m).mulVec l.1) (substitutionReturnPath sigma m l.2)
  let layer (e : Edge Cover) := coverStripLayer c e.1
  let kept := L.filter fun e => e.2 == direction
  have original {d : Edge Cover} (h : d ∈ kept.toFinset) : d ∈ L :=
    (List.mem_filter.mp (List.mem_toFinset.mp h)).1
  have identified (k : Edge Cover) (hk : k ∈ E) (d : Edge Cover)
      (hd : d ∈ coverReturnReadLinks ((sigma.mat^m).mulVec k.1) (substitutionReturnPath sigma m k.2)) :
      d = ((exchangeOccurrence c (z ⟨k,hk⟩) (layer d)).2,
           (exchangeOccurrence c (z ⟨k,hk⟩) (layer d)).1) ∧ layer d < w.length := by
    let j : E := ⟨k,hk⟩
    obtain ⟨pre,post,split,base⟩ := complete j
    obtain ⟨i,hi⟩ := cover_refined_edge_is_completed_read sigma m o k (words j) pre post split base d hd
    have index : layer d = i := by
      rw [hi]
      exact cover_strip_layer_at_cut c (z j) i i.isLt.le
    have len := refined_words_length_eq sigma u (words j) (balanced j) m
    exact ⟨by rw [index]; exact hi, by rw [index,len]; exact i.isLt⟩
  have unique : Set.InjOn layer ↑kept.toFinset := by
    intro d hd e he same
    have a := (identified l hl d (original hd)).1
    have b := (identified l hl e (original he)).1
    rw [same] at a
    exact a.trans b.symm
  have card : kept.toFinset.card = (sigma.iter m l.2).count direction := by
    let base := (sigma.mat^m).mulVec l.1
    let q := sigma.iter m l.2
    let atEdge (i : Fin q.length) := ((exchangeOccurrence base q i).2,(exchangeOccurrence base q i).1)
    have reads : L = List.ofFn atEdge := cover_positive_read_links base q
    have injective : Function.Injective atEdge := by
      intro i j eq
      have a : coverStripLayer base (atEdge i).1 = i := cover_strip_layer_at_cut base q i i.isLt.le
      have b : coverStripLayer base (atEdge j).1 = j := cover_strip_layer_at_cut base q j j.isLt.le
      rw [eq,b] at a
      exact Fin.ext a.symm
    have nd : L.Nodup := reads.symm ▸ List.nodup_ofFn_ofInjective injective
    rw [List.toFinset_card_of_nodup (nd.filter _)]
    have types : L.map Prod.snd = q := by
      rw [reads,List.map_ofFn]
      have eq : (Prod.snd ∘ atEdge) = fun i : Fin q.length => q[i] := by
        funext i
        simp [atEdge,exchangeOccurrence,List.getD]
      rw [eq,show (List.ofFn fun i : Fin q.length => q[i]) = List.map id q from
        List.ofFn_getElem_eq_map q id,List.map_id]
    change (L.filter fun e => e.2 == direction).length = q.count direction
    rw [List.count_eq_length_filter,← types,List.filter_map,List.length_map]
    rfl
  let common (e : Edge Cover) : Prop :=
    ∀ d ∈ pisotRefinedCoverEdges sigma m E, layer d = layer e → d = e
  let P := kept.toFinset.filter common
  let bad := kept.toFinset.filter (fun e => ¬ common e)
  have small : (bad.card:ℝ) ≤ δ*beta^m := by
    by_contra! enough
    let A := bad.image layer
    have cardA : A.card = bad.card :=
      Finset.card_image_of_injOn (fun _ hx _ hy same =>
        unique (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 same)
    have within : A ⊆ Finset.range w.length := by
      intro i hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (identified l hl e (original (Finset.mem_filter.mp he).1)).2
    obtain ⟨i,hi,agree⟩ := layers m hk1 A within (by rwa [cardA])
    obtain ⟨e,he,rank⟩ := Finset.mem_image.mp hi
    have reads : e ∈ L := original (Finset.mem_filter.mp he).1
    apply (Finset.mem_filter.mp he).2
    intro d hd same
    obtain ⟨k,hk,read⟩ := Finset.mem_biUnion.mp hd
    have dEq := (identified k hk d (List.mem_toFinset.mp read)).1
    have eEq := (identified l hl e reads).1
    change layer d = layer e at same
    rw [same,rank] at dEq
    rw [rank] at eEq
    have aligned : exchangeOccurrence c (z ⟨k,hk⟩) i = exchangeOccurrence c (z ⟨l,hl⟩) i :=
      (agree ⟨k,hk⟩).symm.trans (agree ⟨l,hl⟩)
    exact dEq.trans ((congrArg (fun r => (r.2,r.1)) aligned).trans eEq.symm)
  have large : ε*beta^m < (kept.toFinset.card:ℝ) := by
    rw [card]
    exact growth m hk0 l.2
  have split : P.card + bad.card = kept.toFinset.card :=
    Finset.card_filter_add_card_filter_not common
  have splitR : (P.card:ℝ) + (bad.card:ℝ) = (kept.toFinset.card:ℝ) := by exact_mod_cast split
  have half : ε*beta^m = 2*(δ*beta^m) := by dsimp [δ]; ring
  refine ⟨P,by linarith only [large,small,splitR,half],?_⟩
  intro e he
  obtain ⟨keptE,agree⟩ := Finset.mem_filter.mp he
  exact ⟨original keptE,beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp keptE)).2,agree⟩

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- The common layer can be chosen in any prescribed direction.
In a recorded Wilson history this permits a spatial pivot, whose
value is a variable of the native measure. -/
theorem pisot_refined_chart_common_sections_in_direction
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover)) (direction : Axis) :
    ∃ (o : Cover) (K : ℕ), ∀ m ≥ K,
      let c := (sigma.mat^m).mulVec o
      ∀ l ∈ E, ∃ e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
          (substitutionReturnPath sigma m l.2),
        e.2 = direction ∧ ∀ d ∈ pisotRefinedCoverEdges sigma m E, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e := by
  obtain ⟨o,δ,δ0,K,sections⟩ :=
    pisot_refined_chart_common_section_density sigma pisot irreducible lengths E direction
  refine ⟨o,K,fun m hm l hl => ?_⟩
  obtain ⟨P,many,actual⟩ := sections m hm l hl
  have positive : 0 < (P.card:ℝ) :=
    (mul_pos δ0 (pow_pos (zero_lt_one.trans pisot.2.1) _)).trans many
  obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp positive)
  exact ⟨e,actual e he⟩

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- In every sufficiently deep refinement, each original chart edge
contains a layer at which the whole refined chart has one physical
edge. The layer is an actual descendant address of that edge. -/
theorem pisot_refined_chart_common_sections
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover)) :
    ∃ (o : Cover) (K : ℕ), ∀ m ≥ K,
      let c := (sigma.mat^m).mulVec o
      ∀ l ∈ E, ∃ e ∈ coverReturnReadLinks ((sigma.mat^m).mulVec l.1)
          (substitutionReturnPath sigma m l.2),
        ∀ d ∈ pisotRefinedCoverEdges sigma m E, coverStripLayer c d.1 = coverStripLayer c e.1 → d = e := by
  obtain ⟨o,K,H⟩ := pisot_refined_chart_common_sections_in_direction sigma pisot irreducible lengths E 0
  refine ⟨o,K,fun m hm l hl => ?_⟩
  obtain ⟨e,he,_,cut⟩ := H m hm l hl
  exact ⟨e,he,cut⟩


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

/-- A genuine temporal rail supplies arbitrarily many ordered spatial
pivots. The spacing is in the original cover time coordinate and
therefore applies to the native three-slice windows. -/
theorem pisot_refined_spaced_temporal_sections
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover))
    (a direction : Axis) (x : Cover) (M : ℕ)
    (rail : ∀ i : Fin M, spacedCoverTimeEdge a x i ∈ E) :
    ∃ (o : Cover) (K : ℕ), ∀ m ≥ K,
      let c := (sigma.mat^m).mulVec o
      ∃ d : Fin M → Edge Cover,
        (∀ i : Fin M, d i ∈ coverReturnReadLinks ((sigma.mat^m).mulVec (spacedCoverTimeEdge a x i).1)
          (substitutionReturnPath sigma m a) ∧ (d i).2 = direction ∧
          ∀ q ∈ pisotRefinedCoverEdges sigma m E, coverStripLayer c q.1 = coverStripLayer c (d i).1 → q = d i) ∧
        ∀ (i k : Fin M), i < k → (d i).1 a+1 < (d k).1 a := by
  classical
  obtain ⟨o,K₁,sects⟩ := pisot_refined_chart_common_sections_in_direction sigma pisot irreducible
    lengths E direction
  obtain ⟨ε,ε0,K₂,growth⟩ := pisot_iter_direction_growth sigma pisot irreducible lengths a
  refine ⟨o,max K₁ K₂,fun m hm => ?_⟩
  intro c
  choose d paid using fun i : Fin M => sects m ((le_max_left K₁ K₂).trans hm) (spacedCoverTimeEdge a x i) (rail i)
  refine ⟨d,paid,?_⟩
  let L : ℤ := ((sigma.iter m a).count a:ℤ)
  have L1 : 1 ≤ L := by
    have h := (mul_pos ε0 (pow_pos (zero_lt_one.trans pisot.2.1) m)).trans
      (growth m ((le_max_right K₁ K₂).trans hm) a)
    have pos : 0 < (sigma.iter m a).count a := by exact_mod_cast h
    change (1:ℤ) ≤ ((sigma.iter m a).count a:ℤ)
    exact_mod_cast (by omega : 1 ≤ (sigma.iter m a).count a)
  let base := ((sigma.mat^m).mulVec x) a
  have start (i : Fin M) : ((sigma.mat^m).mulVec (spacedCoverTimeEdge a x i).1) a = base+(3*(i.val:ℤ))*L := by
    change ((sigma.mat^m).mulVec (x+((3:ℤ)*(i.val:ℤ)) • (step a : Cover))) a = _
    rw [Matrix.mulVec_add,Matrix.mulVec_smul,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul]
    rw [show (step a : Cover) = Pi.single a 1 by funext b; simp [step_apply,Pi.single_apply],
      Matrix.mulVec_single_one,Matrix.col_apply,sigma.mat_pow_apply]
    rfl
  have interval (i : Fin M) : base+(3*(i.val:ℤ))*L ≤ (d i).1 a ∧
      (d i).1 a ≤ base+(3*(i.val:ℤ))*L+L := by
    have h := cover_positive_read_coord_interval _ (sigma.iter m a) (d i) (paid i).1 a
    rw [start] at h
    exact h
  intro i k hik
  have ord : (3*(i.val:ℤ))+3 ≤ 3*(k.val:ℤ) := by
    have h : i.val < k.val := hik
    omega
  have bound := mul_le_mul_of_nonneg_right ord (by linarith only [L1] : 0 ≤ L)
  nlinarith only [bound,L1,(interval i).2,(interval k).1]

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

open PisotSpec.Subst in
/-- All genuine fine walks in the refinement of a finite chart use one
shared plaquette budget. The chart is given by its coarse addresses.
The covered fine walks may close or switch routes at newly coincident
vertices, and their starting addresses may depend on the depth. -/
theorem pisot_refined_chart_covered_walk_receipts
    (sigma : PisotSpec.Subst 4) {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (E : Finset (Edge Cover)) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      ∃ receipts : Edge Cover → List (Cover × Axis × Axis),
        (∀ L : List (Edge Cover), (L.filter fun e => !(receipts e).isEmpty).Nodup →
          ((L.flatMap receipts).length : ℝ) ≤ ε*beta^m) ∧
        ∀ x : Cover, ∀ p : Walk, stop x p = x →
          (∀ e ∈ coverReturnReadLinks x p, e ∈ pisotRefinedCoverEdges sigma m E) →
          ∀ U : CoverConfig SUtwo,
            returnChord (travel U x p) 1 ≤
              (((coverReturnReadLinks x p).flatMap receipts).map
                fun r => returnChord (travel U r.1 (square r.2.1 r.2.2)) 1).sum := by
  classical
  intro ε ε0
  obtain ⟨o,u,words,balanced,complete⟩ := cover_edges_complete_balanced E
  obtain ⟨K,levels⟩ := pisot_refined_family_covered_walk_receipts sigma pisot irreducible lengths
    u words o balanced ε ε0
  refine ⟨K,fun m hm => ?_⟩
  obtain ⟨R,cap,pay⟩ := levels m hm
  refine ⟨R,cap,fun x p closed covered U => pay x p closed (fun e he => ?_) U⟩
  obtain ⟨l,hl,hr⟩ := Finset.mem_biUnion.mp (covered e he)
  let j : E := ⟨l,hl⟩
  obtain ⟨pre,post,split,base⟩ := complete j
  obtain ⟨i,hi⟩ := cover_refined_edge_is_completed_read sigma m o l (words j) pre post split base
    e (List.mem_toFinset.mp hr)
  have len := refined_words_length_eq sigma u (words j) (balanced j) m
  exact ⟨j,⟨i.val,len.symm ▸ i.isLt⟩,Or.inr hi⟩

open PisotSpec.Subst PisotSpec.OrderedResidueSupport PisotSpec.TileChains PisotSpec.NoRealTrap in
/-- The complete exchange has an o(Perron growth) list of Wilson
plaquettes. Both its width and the number of paid cuts come from the
Pisot proof. No common gauge or small-link condition is needed. -/
theorem pisot_refined_exchange_plaquette_budget (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K,
      ∃ cells : List (Cover × Step × Step), (cells.length : ℝ) ≤ ε*beta^m ∧
        ∀ U : CoverConfig SUtwo,
          returnChord (travel U ((sigma.mat^m).mulVec b)
            (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1 ^ 2 ≤
          2*(cells.length : ℝ)*(cells.map fun c =>
            SUtwo.price (travel U (signedPlaquetteCorner c.1 c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir))).sum := by
  intro ε ε0
  obtain ⟨K,hK⟩ := pisot_refined_exchange_chord_budget sigma pisot irreducible lengths u v b ε ε0
  refine ⟨K,?_⟩
  intro m hm
  obtain ⟨cells,cap,pay⟩ := hK m hm
  refine ⟨cells,cap,?_⟩
  intro U
  have h := pay U
  let f := fun r : Cover × Step × Step =>
    returnChord (travel U (signedPlaquetteCorner r.1 r.2.1 r.2.2) (square r.2.1.dir r.2.2.dir)) 1
  have cs : ((cells.map f).sum)^2 ≤ (cells.length : ℝ)*(cells.map fun r => (f r)^2).sum := by
    have sum_eq (g : Cover × Step × Step → ℝ) :
        (∑ j : Fin cells.length, g cells[j]) = (cells.map g).sum := by
      rw [← List.sum_ofFn]
      congr
      exact List.ofFn_getElem_eq_map cells g
    have e := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun j : Fin cells.length => f cells[j])
    rw [sum_eq f,sum_eq (fun r => (f r)^2),Finset.card_univ,Fintype.card_fin] at e
    exact e
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (cs.trans_eq ?_)
  simp only [f,return_chord_identity_sq]
  rw [List.sum_map_mul_left]
  ring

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

/-- The same receipts project to every spatial cutoff, with multiplicity.
Their construction and bounds are independent of the Wilson coupling. -/
theorem pisot_refined_exchange_torus_plaquette_budget (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (u v : List Axis) (b : Cover) :
    ∀ ε : ℝ, 0 < ε → ∃ K, ∀ m ≥ K, ∀ n : Side,
      ∃ cells : List (Site n × Step × Step), (cells.length : ℝ) ≤ ε*beta^m ∧
        ∀ U : Config SUtwo n,
          returnChord (travel U (exchangeTorusSite n ((sigma.mat^m).mulVec b))
            (refineReturnWalk (substitutionReturnPath sigma m) (exchangedReturnWalk u v))) 1 ^ 2 ≤
          2*(cells.length : ℝ)*(cells.map fun c =>
            SUtwo.price (travel U (signedPlaquetteCorner c.1 c.2.1 c.2.2)
              (square c.2.1.dir c.2.2.dir))).sum := by
  intro ε ε0
  obtain ⟨K,hK⟩ := pisot_refined_exchange_plaquette_budget sigma pisot irreducible lengths u v b ε ε0
  refine ⟨K,?_⟩
  intro m hm n
  obtain ⟨cells,cap,pay⟩ := hK m hm
  refine ⟨cells.map (fun c => (exchangeTorusSite n c.1,c.2)),by simpa using cap,?_⟩
  intro U
  have h := pay (fun e => U (exchangeTorusSite n e.1,e.2))
  simp only [List.length_map,List.map_map]
  simp only [exchange_torus_travel,exchange_torus_corner] at h
  exact h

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

/-- One block depth works for every square type at every base point,
with receipt count at most half the Perron scale. -/
theorem pisot_contracting_square_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ k Q : ℕ, 0 < k ∧ (Q : ℝ) ≤ beta^k/2 ∧
      ∀ b : Cover, ∀ i j : Axis,
        ReturnReceiptBudget ((sigma.mat^k).mulVec b)
          (refineReturnWalk (substitutionReturnPath sigma k) (square i j)) Q := by
  classical
  have cert (p : Axis × Axis) := pisot_refined_exchange_chord_budget sigma pisot irreducible
    lengths [p.1] [p.2] 0 (1/2) (by norm_num)
  choose K hK using cert
  let k := max 1 (Finset.univ.sup K)
  let Q := ⌊beta^k/2⌋₊
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨k,Q,lt_of_lt_of_le (by decide : 0 < 1) (le_max_left _ _),
    Nat.floor_le (by positivity),?_⟩
  intro b i j
  have hk : K (i,j) ≤ k := (Finset.le_sup (f := K) (Finset.mem_univ (i,j))).trans
    (le_max_right _ _)
  obtain ⟨cells,len,pay⟩ := hK (i,j) k hk
  have base : ReturnReceiptBudget 0
      (refineReturnWalk (substitutionReturnPath sigma k) (square i j)) Q := by
    refine ⟨cells.map (fun c => (signedPlaquetteCorner c.1 c.2.1 c.2.2,c.2.1.dir,c.2.2.dir)),
      ?_,?_⟩
    · rw [List.length_map]
      exact Nat.le_floor (by simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using len)
    · intro U
      have h := pay U
      simp only [Matrix.mulVec_zero,exchanged_singleton_return_is_square] at h
      simp only [List.map_map]
      exact h
  simpa only [add_zero] using base.translate ((sigma.mat^k).mulVec b)

/-- A geometric normalized receipt bound at all block depths, uniform
over the based elementary squares. -/
theorem pisot_geometric_square_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ k Q : ℕ, 0 < k ∧ (Q : ℝ)/beta^k ≤ 1/2 ∧
      ∀ b : Cover, ∀ i j : Axis, ∀ r : ℕ,
        ReturnReceiptBudget ((sigma.mat^(r*k)).mulVec b)
          (refineReturnWalk (substitutionReturnPath sigma (r*k)) (square i j)) (Q^r) := by
  obtain ⟨k,Q,k0,bound,pay⟩ := pisot_contracting_square_receipts sigma pisot irreducible lengths
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨k,Q,k0,(div_le_iff₀ (pow_pos hb k)).mpr ?_,?_⟩
  · linarith only [bound]
  · intro b i j r
    have zero : refineReturnWalk (substitutionReturnPath sigma 0) (square i j) = square i j := rfl
    have initial : ReturnReceiptBudget ((sigma.mat^0).mulVec b)
        (refineReturnWalk (substitutionReturnPath sigma 0) (square i j)) 1 := by
      rw [zero,pow_zero,Matrix.one_mulVec]
      exact ⟨[(b,i,j)],le_rfl,fun U => by simp⟩
    simpa using initial.iterate sigma k Q 0 pay r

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

/-- A single block size gives geometric decay of the normalized count
for every closed ordered return, including at intermediate depths.
The prefactor depends on the initial walk. -/
theorem pisot_geometric_return_receipts (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (b : Cover) (w : Walk), stop b w = b → ∃ C : ℕ, ∀ m : ℕ,
        ∃ cells : List (Cover × Axis × Axis),
          (cells.length : ℝ)/beta^m ≤ (C : ℝ)*(1/2)^(m/k) ∧
          ∀ U : CoverConfig SUtwo,
            returnChord (travel U ((sigma.mat^m).mulVec b)
              (refineReturnWalk (substitutionReturnPath sigma m) w)) 1 ≤
              (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum := by
  classical
  obtain ⟨k,Q,k0,cap,pay⟩ := pisot_contracting_square_receipts sigma pisot irreducible lengths
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨k,k0,?_⟩
  intro b w closed
  let size (r : ℕ) := (refineReturnWalk (substitutionReturnPath sigma r) w).length^2
  let C := (Finset.range k).sup size
  refine ⟨C,?_⟩
  intro m
  let r := m%k
  let j := m/k
  have decomp : r+j*k = m := by
    dsimp [r,j]
    rw [mul_comm]
    exact Nat.mod_add_div m k
  have root : stop ((sigma.mat^r).mulVec b) (refineReturnWalk (substitutionReturnPath sigma r) w) =
      (sigma.mat^r).mulVec b := by
    rw [refine_return_stop _ _ (substitution_cover_endpoint sigma r),closed]
  have init : ReturnReceiptBudget ((sigma.mat^r).mulVec b)
      (refineReturnWalk (substitutionReturnPath sigma r) w) (size r) :=
    ReturnReceiptBudget.of_closed _ _ root
  have cert := init.iterate sigma k Q r pay j
  rw [decomp] at cert
  obtain ⟨cells,len,h⟩ := cert
  refine ⟨cells,?_ ,h⟩
  have sr : size r ≤ C := Finset.le_sup (Finset.mem_range.mpr (Nat.mod_lt _ k0))
  have count : (cells.length : ℝ) ≤ (C : ℝ)*(Q : ℝ)^j := by
    exact_mod_cast len.trans (Nat.mul_le_mul_right (Q^j) sr)
  have ratio : (Q : ℝ)/beta^k ≤ 1/2 := by
    apply (div_le_iff₀ (pow_pos hb k)).mpr
    linarith only [cap]
  have den : beta^m = beta^r*(beta^k)^j := by
    conv_lhs => rw [← decomp]
    rw [pow_add,mul_comm j k,pow_mul]
  have base : 1 ≤ beta^r := one_le_pow₀ pisot.2.1.le
  calc
    _ ≤ ((C : ℝ)*(Q : ℝ)^j)/beta^m := div_le_div_of_nonneg_right count (pow_pos hb _).le
    _ ≤ ((C : ℝ)*(Q : ℝ)^j)/(beta^k)^j := by
      rw [den]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (le_mul_of_one_le_left (by positivity) base)
    _ = (C : ℝ)*((Q : ℝ)/beta^k)^j := by rw [div_pow,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ratio _) (Nat.cast_nonneg _)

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

/-- Choose a dyadic number of blocks so the Perron-normalized receipt
price is pointwise bounded, before any terminal weighting. -/
theorem pisot_bounded_normalized_receipt_cost (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ k : ℕ, 0 < k ∧
      ∀ (b : Cover) (w : Walk), stop b w = b → ∃ C : ℕ, ∀ B : ℝ, 0 ≤ B →
        let m := k * Nat.clog 2 ⌈B⌉₊
        ∃ cells : List (Cover × Axis × Axis),
          (∀ U : CoverConfig SUtwo, returnChord (travel U ((sigma.mat^m).mulVec b)
              (refineReturnWalk (substitutionReturnPath sigma m) w)) 1 ≤
              (cells.map fun c => returnChord (travel U c.1 (square c.2.1 c.2.2)) 1).sum) ∧
          ∀ U : CoverConfig SUtwo,
            B*((cells.map fun c => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))).sum
                / beta^m) ≤ 2*(C : ℝ) := by
  obtain ⟨k,k0,hk⟩ := pisot_geometric_return_receipts sigma pisot irreducible lengths
  have hb := zero_lt_one.trans pisot.2.1
  refine ⟨k,k0,?_⟩
  intro b w closed
  obtain ⟨C,hC⟩ := hk b w closed
  refine ⟨C,?_⟩
  intro B B0 m
  let j := Nat.clog 2 ⌈B⌉₊
  have quotient : m/k = j := by
    dsimp only [m,j]
    rw [Nat.mul_comm,Nat.mul_div_cancel _ k0]
  obtain ⟨cells,cap,pay⟩ := hC m
  rw [quotient] at cap
  refine ⟨cells,pay,?_⟩
  intro U
  let price := fun c : Cover × Axis × Axis => SUtwo.price (travel U c.1 (square c.2.1 c.2.2))
  have psum : (cells.map price).sum ≤ (cells.length : ℝ)*2 := by
    clear cap pay
    induction cells with
    | nil => simp
    | cons c cells ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      have h : price c ≤ 2 := (SUtwo.price_range _).2
      linarith only [ih,h]
  have Bcap : B ≤ (2 : ℝ)^j := by
    refine (Nat.le_ceil B).trans ?_
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈B⌉₊
  have normCost : (cells.map price).sum / beta^m ≤ 2*(C : ℝ)*(1/2)^j := by
    have h := div_le_div_of_nonneg_right psum (pow_pos hb m).le
    rw [mul_comm (cells.length : ℝ),mul_div_assoc] at h
    exact h.trans ((mul_le_mul_of_nonneg_left cap (by norm_num)).trans_eq (by ring))
  change B*((cells.map price).sum/beta^m) ≤ _
  refine (mul_le_mul_of_nonneg_left normCost B0).trans ?_
  refine (mul_le_mul_of_nonneg_right Bcap (by positivity)).trans_eq ?_
  rw [show (1/2 : ℝ) = 2⁻¹ by norm_num,inv_pow]
  have h : (2:ℝ)^j ≠ 0 := by positivity
  field_simp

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

set_option maxHeartbeats 1150000 in
/-- Transfer the Pisot receipt contraction to the Wilson prices of
all closed words of a prescribed length. One constant works at every
base point and every torus cutoff. -/
theorem pisot_torus_return_price_normalized (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (L : ℕ) :
    ∃ k C : ℕ, 0 < k ∧ ∀ (b : Cover) (w : Walk), w.length = L → stop b w = b →
      ∀ (m : ℕ) (n : Side) (U : Config SUtwo n),
        SUtwo.price (travel (substitutionTorusReturnField sigma m U) (exchangeTorusSite n b) w) / beta^m ≤
          2*(C:ℝ)*(1/2)^(m/k) := by
  classical
  obtain ⟨k,k0,pay⟩ := pisot_geometric_return_receipts sigma pisot irreducible lengths
  let _ : Fintype Step := Fintype.ofEquiv (Axis × Bool)
    ⟨fun x => ⟨x.1,x.2⟩, fun s => (s.dir,s.neg),fun _ => rfl,fun _ => rfl⟩
  let cost (w : Fin L → Step) := if hw : stop (0 : Cover) (List.ofFn w) = 0 then
    (pay 0 (List.ofFn w) hw).choose else 0
  let C := Finset.univ.sup cost
  refine ⟨k,C,k0,?_⟩
  intro b w len closed m n U
  let word := fun i : Fin L => w.get (i.cast len.symm)
  have code : List.ofFn word = w := by
    subst L
    exact List.ofFn_get w
  have zero : stop (0 : Cover) (List.ofFn word) = 0 := by
    rw [code]
    have h := stop_shift b 0 w
    rw [add_zero,closed] at h
    exact add_left_cancel (by simpa only [add_zero] using h.symm)
  have pkg := (pay 0 (List.ofFn word) zero).choose_spec m
  change ∃ cells : List (Cover × Axis × Axis),
    (cells.length : ℝ)/beta^m ≤ ((pay 0 (List.ofFn word) zero).choose : ℝ)*(1/2)^(m/k) ∧ _ at pkg
  obtain ⟨cells,cap,read⟩ := pkg
  have count : (cells.length : ℝ)/beta^m ≤ (C:ℝ)*(1/2)^(m/k) := by
    have h : (pay 0 (List.ofFn word) zero).choose ≤ C := by
      have size : cost word ≤ C := Finset.le_sup (Finset.mem_univ word)
      simpa only [cost,dif_pos zero] using size
    exact cap.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity))
  let x := (sigma.mat^m).mulVec b
  let V : CoverConfig SUtwo := fun e => U (exchangeTorusSite n (x+e.1),e.2)
  have paid := read V
  simp only [code,Matrix.mulVec_zero] at paid
  have shifted : travel V 0 (refineReturnWalk (substitutionReturnPath sigma m) w) =
      travel U (exchangeTorusSite n x) (refineReturnWalk (substitutionReturnPath sigma m) w) := by
    let field : CoverConfig SUtwo := fun e => U (exchangeTorusSite n e.1,e.2)
    have h := cover_travel_shift field x 0 (refineReturnWalk (substitutionReturnPath sigma m) w)
    rw [add_zero] at h
    exact h.trans (exchange_torus_travel n U x _)
  rw [shifted] at paid
  have chord2 (u : SUtwo.El) : returnChord u 1 ≤ 2 := by
    unfold returnChord
    simpa only [Orient.lift_norm,one_add_one_eq_two] using
      norm_sub_le (Orient.lift u : Quaternion ℝ) (Orient.lift (1:SUtwo.El) : Quaternion ℝ)
  have cellCap : (cells.map fun c => returnChord (travel V c.1 (square c.2.1 c.2.2)) 1).sum ≤ 2*(cells.length:ℝ) := by
    clear cap count paid read
    induction cells with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
      linarith only [ih,chord2 (travel V c.1 (square c.2.1 c.2.2))]
  rw [substitution_torus_return_field_read]
  let u := travel U (exchangeTorusSite n x) (refineReturnWalk (substitutionReturnPath sigma m) w)
  have price : SUtwo.price u ≤ returnChord u 1 := by
    have h := mul_le_mul_of_nonneg_right (chord2 u) (show 0 ≤ returnChord u 1 from norm_nonneg _)
    have sq : (returnChord u 1)^2 ≤ 2*returnChord u 1 := by simpa only [pow_two] using h
    rw [return_chord_identity_sq] at sq
    linarith only [sq]
  have b0 := zero_lt_one.trans pisot.2.1
  refine (div_le_div_of_nonneg_right (price.trans (paid.trans cellCap)) (pow_pos b0 _).le).trans ?_
  rw [mul_div_assoc]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left count (by norm_num : (0:ℝ) ≤ 2)

/-- The same normalized receipt estimate compares the ordered
return on two genuine Wilson replicas, at their common base point. -/
theorem pisot_torus_paired_return_chord_normalized (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ}
    (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (L : ℕ) :
    ∃ k C : ℕ, 0 < k ∧ ∀ (b : Cover) (w : Walk), w.length = L → stop b w = b →
      ∀ (m : ℕ) (n : Side) (U V : Config SUtwo n),
        (returnChord (travel (substitutionTorusReturnField sigma m U) (exchangeTorusSite n b) w)
          (travel (substitutionTorusReturnField sigma m V) (exchangeTorusSite n b) w))^2 / beta^m ≤
            16*(C:ℝ)*(1/2)^(m/k) := by
  obtain ⟨k,C,k0,paid⟩ := pisot_torus_return_price_normalized sigma pisot irreducible lengths L
  refine ⟨k,C,k0,?_⟩
  intro b w len closed m n U V
  let u := travel (substitutionTorusReturnField sigma m U) (exchangeTorusSite n b) w
  let v := travel (substitutionTorusReturnField sigma m V) (exchangeTorusSite n b) w
  have tri := returnChord_triangle u 1 v
  rw [returnChord_symm 1 v] at tri
  have sq := pow_le_pow_left₀ (show 0 ≤ returnChord u v from norm_nonneg _) tri 2
  have chord : (returnChord u v)^2 ≤ 4*(SUtwo.price u+SUtwo.price v) := by
    nlinarith only [sq,return_chord_identity_sq u,return_chord_identity_sq v,
      sq_nonneg (returnChord u 1-returnChord v 1)]
  have den := pow_pos (zero_lt_one.trans pisot.2.1) m
  change (returnChord u v)^2 / beta^m ≤ _
  refine (div_le_div_of_nonneg_right chord den.le).trans ?_
  rw [mul_div_assoc,add_div]
  have p := paid b w len closed m n U
  have q := paid b w len closed m n V
  change SUtwo.price u / beta^m ≤ _ at p
  change SUtwo.price v / beta^m ≤ _ at q
  linarith only [p,q]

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

open PisotSpec.Subst in
/-- Every direction grows at the Perron rate in every sufficiently refined word. -/
theorem pisot_refined_direction_count_lower (sigma : PisotSpec.Subst 4)
    {beta : ℝ} {ell : Fin 4 → ℝ} (pisot : PisotSpec.IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (direction : Axis) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℕ, ∀ m ≥ k, ∀ i : Axis,
      ε*beta^m < ((sigma.iter m i).count direction:ℝ) :=
  pisot_iter_direction_growth sigma pisot irr lengths direction

open PisotSpec.Subst PisotSpec.OrderedResidueSupport in
/-- A positive occurrence lies between the start and the full coordinate count. -/
theorem cover_positive_occurrence_coord_interval (b : Cover) (w : List Axis)
    (e : Edge Cover) (he : e ∈ coverReturnReadLinks b (positiveWalk w)) (a : Axis) :
    b a ≤ e.1 a ∧ e.1 a ≤ b a+(w.count a:ℤ) :=
  cover_positive_read_coord_interval b w e he a

end

end Foundations.Substitutions.WilsonTick
