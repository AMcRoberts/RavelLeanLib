import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.ExcisionSupportBundles
import Foundations.Homology.UnionIntersectionHomology
import Foundations.Homology.ReducedHomologyComponents

namespace Foundations.PolygonGeometry.Core
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.ReducedHomologyComponents

variable {X : Type*} [TopologicalSpace X]

abbrev QPoint := ℚ × ℚ


def qOrient (a b c : QPoint) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)


def qPointInTriangleCCW (a b c p : QPoint) : Prop :=
  0 ≤ qOrient a b p ∧ 0 ≤ qOrient b c p ∧ 0 ≤ qOrient c a p


def orientR (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)


lemma orientR_cyclic (a b c : ℝ × ℝ) : orientR b c a = orientR a b c := by
  dsimp [orientR]
  ring


structure PolygonLoop where
  vertices : List (ℝ × ℝ)
  atLeastThree : 3 ≤ vertices.length


def polygonVertexCCWConvex (prev cur next : ℝ × ℝ) : Prop :=
  0 < orientR prev cur next


def pointInTriangleCCW (a b c p : ℝ × ℝ) : Prop :=
  0 ≤ orientR a b p ∧ 0 ≤ orientR b c p ∧ 0 ≤ orientR c a p


noncomputable def firstArgmaxReal : List (Nat × ℝ) → Option (Nat × ℝ)
  | [] => none
  | x :: xs =>
      some <| xs.foldl (fun best y => if best.2 < y.2 then y else best) x

@[simp] lemma firstArgmaxReal_nil : firstArgmaxReal [] = none := rfl

@[simp] lemma firstArgmaxReal_singleton (x : Nat × ℝ) :
    firstArgmaxReal [x] = some x := by
  rfl

lemma firstArgmaxReal_ne_none {x : Nat × ℝ} {xs : List (Nat × ℝ)} :
    firstArgmaxReal (x :: xs) ≠ none := by
  simp [firstArgmaxReal]


lemma firstArgmaxReal_exists (x : Nat × ℝ) (xs : List (Nat × ℝ)) :
    ∃ y, firstArgmaxReal (x :: xs) = some y := by
  cases h : firstArgmaxReal (x :: xs) with
  | none =>
      exact False.elim (firstArgmaxReal_ne_none (x := x) (xs := xs) h)
  | some y =>
      exact ⟨y, rfl⟩



def shoelaceTermR (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1


def signedArea2RAux (first prev : ℝ × ℝ) : List (ℝ × ℝ) → ℝ
  | [] => shoelaceTermR prev first
  | x :: xs => shoelaceTermR prev x + signedArea2RAux first x xs


def signedArea2R : List (ℝ × ℝ) → ℝ
  | [] => 0
  | first :: rest => signedArea2RAux first first rest


def polygonEdgeAt (vs : List (ℝ × ℝ)) (i : Fin vs.length) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (vs.get i, vs.get ⟨(i.val + 1) % vs.length,
    by
      have hi : 0 < vs.length := Nat.pos_of_ne_zero (by
        intro hz
        simpa [hz] using i.isLt)
      exact Nat.mod_lt _ hi⟩)


def closedSegmentR (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
    p = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)}


lemma left_mem_closedSegmentR (a b : ℝ × ℝ) : a ∈ closedSegmentR a b := by
  refine ⟨0, by simp, ?_⟩
  ext <;> simp


lemma right_mem_closedSegmentR (a b : ℝ × ℝ) : b ∈ closedSegmentR a b := by
  refine ⟨1, by simp, ?_⟩
  ext <;> simp


def polygonEdgesAdjacent (P : PolygonLoop)
    (i j : Fin P.vertices.length) : Prop :=
  i = j ∨
    (i.val + 1) % P.vertices.length = j.val ∨
    (j.val + 1) % P.vertices.length = i.val


def IsGeometricallySimplePolygonLoop (P : PolygonLoop) : Prop :=
  P.vertices.Nodup ∧
    ∀ i j : Fin P.vertices.length,
      ¬ polygonEdgesAdjacent P i j →
      Disjoint (closedSegmentR (polygonEdgeAt P.vertices i).1
          (polygonEdgeAt P.vertices i).2)
        (closedSegmentR (polygonEdgeAt P.vertices j).1
          (polygonEdgeAt P.vertices j).2)


lemma isGeometricallySimplePolygonLoop_nodup {P : PolygonLoop}
    (h : IsGeometricallySimplePolygonLoop P) : P.vertices.Nodup := h.1


lemma isGeometricallySimplePolygonLoop_nonadjacent {P : PolygonLoop}
    (h : IsGeometricallySimplePolygonLoop P) {i j : Fin P.vertices.length}
    (hij : ¬ polygonEdgesAdjacent P i j) :
    Disjoint (closedSegmentR (polygonEdgeAt P.vertices i).1
        (polygonEdgeAt P.vertices i).2)
      (closedSegmentR (polygonEdgeAt P.vertices j).1
        (polygonEdgeAt P.vertices j).2) :=
  h.2 i j hij


def IsNormalizedCCWSimplePolygon (P : PolygonLoop) : Prop :=
  IsGeometricallySimplePolygonLoop P ∧ 0 < signedArea2R P.vertices


def polygonPrevIndex (P : PolygonLoop) (i : Fin P.vertices.length) : Fin P.vertices.length :=
  ⟨(i.val + P.vertices.length - 1) % P.vertices.length,
    by
      have hlen : 0 < P.vertices.length := Nat.pos_of_ne_zero (by
        intro hz
        simpa [hz] using i.isLt)
      exact Nat.mod_lt _ hlen⟩


def polygonNextIndex (P : PolygonLoop) (i : Fin P.vertices.length) : Fin P.vertices.length :=
  ⟨(i.val + 1) % P.vertices.length,
    by
      have hlen : 0 < P.vertices.length := Nat.pos_of_ne_zero (by
        intro hz
        simpa [hz] using i.isLt)
      exact Nat.mod_lt _ hlen⟩


def PolygonEarAt (P : PolygonLoop) (i : Fin P.vertices.length) : Prop :=
  let ip := polygonPrevIndex P i
  let inx := polygonNextIndex P i
  let prev := P.vertices.get ip
  let cur := P.vertices.get i
  let next := P.vertices.get inx
  polygonVertexCCWConvex prev cur next ∧
    ∀ j : Fin P.vertices.length,
      j ≠ ip → j ≠ i → j ≠ inx →
      ¬ pointInTriangleCCW prev cur next (P.vertices.get j)


def HasPolygonEar (P : PolygonLoop) : Prop :=
  ∃ i : Fin P.vertices.length, PolygonEarAt P i


private lemma firstArgmaxReal_fold_mem (x : Nat × ℝ) (xs : List (Nat × ℝ)) :
    xs.foldl (fun best y => if best.2 < y.2 then y else best) x ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      by_cases hxy : x.2 < y.2
      · rw [if_pos hxy]
        exact List.mem_cons_of_mem x (ih y)
      · rw [if_neg hxy]
        have hmem := ih x
        rcases List.mem_cons.mp hmem with hEq | hTail
        · exact List.mem_cons.mpr (Or.inl hEq)
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem y hTail))


lemma firstArgmaxReal_some_mem {xs : List (Nat × ℝ)} {y : Nat × ℝ}
    (h : firstArgmaxReal xs = some y) : y ∈ xs := by
  cases xs with
  | nil => simp [firstArgmaxReal] at h
  | cons x xs =>
      simp only [firstArgmaxReal, Option.some.injEq] at h
      subst y
      exact firstArgmaxReal_fold_mem x xs


lemma closedSegmentR_comm (a b : ℝ × ℝ) : closedSegmentR a b = closedSegmentR b a := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - t, ?_, ?_⟩
    · constructor <;> linarith [ht.1, ht.2]
    · ext <;> dsimp <;> ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 - t, ?_, ?_⟩
    · constructor <;> linarith [ht.1, ht.2]
    · ext <;> dsimp <;> ring


noncomputable def lineDistanceNumeratorSqR
    (a b p : ℝ × ℝ) : ℝ :=
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let cross := dx * (p.2 - a.2) - dy * (p.1 - a.1)
  cross ^ 2


noncomputable def polygonEarInteriorIndices (P : PolygonLoop)
    (i : Fin P.vertices.length) : List (Fin P.vertices.length) :=
  haveI := Classical.propDecidable
  ((Finset.univ : Finset (Fin P.vertices.length)).filter fun j =>
    j ≠ polygonPrevIndex P i ∧ j ≠ i ∧ j ≠ polygonNextIndex P i ∧
      pointInTriangleCCW
        (P.vertices.get (polygonPrevIndex P i))
        (P.vertices.get i)
        (P.vertices.get (polygonNextIndex P i))
        (P.vertices.get j)).toList


noncomputable def polygonEarObstructionScores (P : PolygonLoop)
    (i : Fin P.vertices.length) : List (Nat × ℝ) :=
  (polygonEarInteriorIndices P i).map fun j =>
    (j.val,
      lineDistanceNumeratorSqR
        (P.vertices.get (polygonPrevIndex P i))
        (P.vertices.get (polygonNextIndex P i))
        (P.vertices.get j))


noncomputable def polygonEarSelectedObstruction (P : PolygonLoop)
    (i : Fin P.vertices.length) : Option (Nat × ℝ) :=
  firstArgmaxReal (polygonEarObstructionScores P i)

lemma polygonEarSelectedObstruction_mem (P : PolygonLoop)
    (i : Fin P.vertices.length) (z : Nat × ℝ)
    (hz : polygonEarSelectedObstruction P i = some z) :
    z ∈ polygonEarObstructionScores P i := by
  exact firstArgmaxReal_some_mem hz

lemma polygonEarSelectedObstruction_none_iff (P : PolygonLoop)
    (i : Fin P.vertices.length) :
    polygonEarSelectedObstruction P i = none ↔
      polygonEarObstructionScores P i = [] := by
  unfold polygonEarSelectedObstruction
  constructor
  · intro h
    cases hs : polygonEarObstructionScores P i with
    | nil => rfl
    | cons x xs =>
        have hex := firstArgmaxReal_exists x xs
        rcases hex with ⟨y, hy⟩
        rw [hs] at h
        rw [h] at hy
        contradiction
  · intro h
    rw [h]
    rfl



lemma polygonEarObstructionScores_nil_iff (P : PolygonLoop)
    (i : Fin P.vertices.length) :
    polygonEarObstructionScores P i = [] ↔ polygonEarInteriorIndices P i = [] := by
  unfold polygonEarObstructionScores
  simp


lemma polygonEarSelectedObstruction_index_mem (P : PolygonLoop)
    (i : Fin P.vertices.length) (k : Nat) (score : ℝ)
    (hsel : polygonEarSelectedObstruction P i = some (k, score)) :
    ∃ j : Fin P.vertices.length,
      j ∈ polygonEarInteriorIndices P i ∧ j.val = k := by
  have hm : (k, score) ∈ polygonEarObstructionScores P i :=
    polygonEarSelectedObstruction_mem P i (k, score) hsel
  unfold polygonEarObstructionScores at hm
  simp only [List.mem_map] at hm
  rcases hm with ⟨j, hj, hpair⟩
  refine ⟨j, hj, ?_⟩
  exact congrArg Prod.fst hpair


lemma polygonEarAt_of_convex_obstructionScores_nil (P : PolygonLoop)
    (i : Fin P.vertices.length)
    (hconv : polygonVertexCCWConvex
      (P.vertices.get (polygonPrevIndex P i))
      (P.vertices.get i)
      (P.vertices.get (polygonNextIndex P i)))
    (hnil : polygonEarObstructionScores P i = []) :
    PolygonEarAt P i := by
  have hidx : polygonEarInteriorIndices P i = [] :=
    (polygonEarObstructionScores_nil_iff P i).1 hnil
  refine ⟨hconv, ?_⟩
  intro j hjp hji hjn htri
  haveI := Classical.propDecidable
  have hjmem : j ∈ polygonEarInteriorIndices P i := by
    unfold polygonEarInteriorIndices
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjp, hji, hjn, htri⟩
  rw [hidx] at hjmem
  exact absurd hjmem List.not_mem_nil


def HasNoFlatPolygonVertices (P : PolygonLoop) : Prop :=
  ∀ i : Fin P.vertices.length,
    orientR (P.vertices.get (polygonPrevIndex P i))
      (P.vertices.get i) (P.vertices.get (polygonNextIndex P i)) ≠ 0


def IsLeftmostLowestVertex (P : PolygonLoop) (i : Fin P.vertices.length) : Prop :=
  ∀ j : Fin P.vertices.length,
    (P.vertices.get i).1 < (P.vertices.get j).1 ∨
      ((P.vertices.get i).1 = (P.vertices.get j).1 ∧
        (P.vertices.get i).2 ≤ (P.vertices.get j).2)




lemma polygon_exists_leftmostLowestVertex (P : PolygonLoop) :
    ∃ i : Fin P.vertices.length, IsLeftmostLowestVertex P i := by
  classical
  let s : Finset (Fin P.vertices.length) := Finset.univ
  have hs : s.Nonempty := by
    have hmin := P.atLeastThree
    have hlen : 0 < P.vertices.length := by omega
    exact ⟨⟨0, hlen⟩, by simp [s]⟩
  obtain ⟨i, hi, hxmin⟩ := s.exists_min_image (fun j => (P.vertices.get j).1) hs
  let sx := s.filter fun j => (P.vertices.get j).1 = (P.vertices.get i).1
  have hsx : sx.Nonempty := by
    refine ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  obtain ⟨k, hk, hymin⟩ := sx.exists_min_image (fun j => (P.vertices.get j).2) hsx
  have hkx : (P.vertices.get k).1 = (P.vertices.get i).1 :=
    (Finset.mem_filter.mp hk).2
  refine ⟨k, ?_⟩
  intro j
  by_cases hx : (P.vertices.get k).1 = (P.vertices.get j).1
  · right
    refine ⟨hx, ?_⟩
    apply hymin j
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.symm.trans hkx⟩
  · left
    have hle := hxmin j (Finset.mem_univ j)
    have hle' : (P.vertices.get k).1 ≤ (P.vertices.get j).1 := by
      rw [hkx]
      exact hle
    exact lt_of_le_of_ne hle' hx


def PolygonConvexCandidate (P : PolygonLoop) (i : Fin P.vertices.length) : Prop :=
  polygonVertexCCWConvex
    (P.vertices.get (polygonPrevIndex P i))
    (P.vertices.get i)
    (P.vertices.get (polygonNextIndex P i))


noncomputable def polygonEarObstructionCount (P : PolygonLoop) (i : Fin P.vertices.length) : ℕ :=
  (polygonEarInteriorIndices P i).length


def HasStrictEarDescent (P : PolygonLoop) : Prop :=
  ∀ i : Fin P.vertices.length, PolygonConvexCandidate P i →
    polygonEarObstructionScores P i ≠ [] →
      ∃ j : Fin P.vertices.length,
        PolygonConvexCandidate P j ∧
          polygonEarObstructionCount P j < polygonEarObstructionCount P i


lemma polygonEarAt_of_convex_obstructionCount_zero (P : PolygonLoop)
    (i : Fin P.vertices.length) (hconv : PolygonConvexCandidate P i)
    (hzero : polygonEarObstructionCount P i = 0) : PolygonEarAt P i := by
  apply polygonEarAt_of_convex_obstructionScores_nil P i hconv
  apply (polygonEarObstructionScores_nil_iff P i).2
  unfold polygonEarObstructionCount at hzero
  exact List.eq_nil_iff_length_eq_zero.mpr hzero


lemma hasPolygonEar_of_strict_descent_from_candidate (P : PolygonLoop)
    (hdesc : HasStrictEarDescent P)
    (i : Fin P.vertices.length) (hconv : PolygonConvexCandidate P i) :
    HasPolygonEar P := by
  classical
  suffices h : ∀ m : ℕ, ∀ (j : Fin P.vertices.length),
      polygonEarObstructionCount P j = m → PolygonConvexCandidate P j → HasPolygonEar P by
    exact h (polygonEarObstructionCount P i) i rfl hconv
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro j hjm hjconv
      by_cases hzero : polygonEarObstructionCount P j = 0
      · exact ⟨j, polygonEarAt_of_convex_obstructionCount_zero P j hjconv hzero⟩
      · have hnil : polygonEarObstructionScores P j ≠ [] := by
          intro hs
          have hi0 : polygonEarInteriorIndices P j = [] :=
            (polygonEarObstructionScores_nil_iff P j).1 hs
          exact hzero (by simp [polygonEarObstructionCount, hi0])
        rcases hdesc j hjconv hnil with ⟨k, hkconv, hklt⟩
        exact ih (polygonEarObstructionCount P k) (by simpa [hjm] using hklt) k rfl hkconv


lemma polygon_ear_exists_strict_of_extreme_and_descent (P : PolygonLoop)
    (hP : IsNormalizedCCWSimplePolygon P)
    (hflat : HasNoFlatPolygonVertices P)
    (hextreme : ∀ i : Fin P.vertices.length, IsLeftmostLowestVertex P i →
      PolygonConvexCandidate P i)
    (hdesc : HasStrictEarDescent P) : HasPolygonEar P := by
  rcases polygon_exists_leftmostLowestVertex P with ⟨i, hi⟩
  exact hasPolygonEar_of_strict_descent_from_candidate P hdesc i (hextreme i hi)



noncomputable def erasePolygonVertex (P : PolygonLoop)
    (i : Fin P.vertices.length) (hlen : 3 < P.vertices.length) : PolygonLoop :=
  { vertices := P.vertices.eraseIdx i.val
    atLeastThree := by
      rw [List.length_eraseIdx, if_pos i.isLt]
      omega }






lemma leftmostLowest_x_le (P : PolygonLoop) {i : Fin P.vertices.length}
    (hi : IsLeftmostLowestVertex P i) (j : Fin P.vertices.length) :
    (P.vertices.get i).1 ≤ (P.vertices.get j).1 := by
  rcases hi j with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq


def LiesBetweenR (a b c : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧
    b = ((1 - t) * a.1 + t * c.1, (1 - t) * a.2 + t * c.2)


private noncomputable def firstArgmaxRealStep (best y : Nat × ℝ) : Nat × ℝ :=
  if best.2 < y.2 then y else best


lemma firstArgmaxRealStep_ge_left (best y : Nat × ℝ) :
    best.2 ≤ (firstArgmaxRealStep best y).2 := by
  unfold firstArgmaxRealStep
  by_cases h : best.2 < y.2
  · simp [h, le_of_lt h]
  · simp [h]


lemma firstArgmaxRealStep_ge_right (best y : Nat × ℝ) :
    y.2 ≤ (firstArgmaxRealStep best y).2 := by
  unfold firstArgmaxRealStep
  by_cases h : best.2 < y.2
  · simp [h]
  · simp [h, le_of_not_gt h]


lemma firstArgmaxReal_fold_ge (best : Nat × ℝ) (xs : List (Nat × ℝ)) :
    best.2 ≤ (xs.foldl firstArgmaxRealStep best).2 ∧
      ∀ y ∈ xs, y.2 ≤ (xs.foldl firstArgmaxRealStep best).2 := by
  induction xs generalizing best with
  | nil => simp
  | cons y ys ih =>
      simp only [List.foldl_cons]
      have hstepL := firstArgmaxRealStep_ge_left best y
      have hstepR := firstArgmaxRealStep_ge_right best y
      rcases ih (firstArgmaxRealStep best y) with ⟨hbest, htail⟩
      constructor
      · exact hstepL.trans hbest
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hstepR.trans hbest
        · exact htail z hz


lemma firstArgmaxReal_some_is_max {xs : List (Nat × ℝ)} {y : Nat × ℝ}
    (hy : firstArgmaxReal xs = some y) :
    ∀ z ∈ xs, z.2 ≤ y.2 := by
  cases xs with
  | nil => simp at hy
  | cons x xs =>
      change some (xs.foldl (fun best z => if best.2 < z.2 then z else best) x) = some y at hy
      have hEq : xs.foldl firstArgmaxRealStep x = y := by
        exact Option.some.inj hy
      intro z hz
      rw [← hEq]
      rcases List.mem_cons.mp hz with heq | hz
      · rw [heq]
        exact (firstArgmaxReal_fold_ge x xs).1
      · exact (firstArgmaxReal_fold_ge x xs).2 z hz



















def NormalizedTriangleHasEar : Prop :=
  ∀ P : PolygonLoop, IsNormalizedCCWSimplePolygon P →
    P.vertices.length = 3 → HasPolygonEar P



lemma signedArea2R_three (a b c : ℝ × ℝ) :
    signedArea2R [a, b, c] = orientR a b c := by
  simp [signedArea2R, signedArea2RAux, shoelaceTermR, orientR]
  ring


lemma normalizedTriangle_hasEar : NormalizedTriangleHasEar := by
  intro P hP hlen
  rcases hvs : P.vertices with _ | ⟨a, rest⟩
  · simp [hvs] at hlen
  rcases hrest : rest with _ | ⟨b, rest2⟩
  · simp [hvs, hrest] at hlen
  rcases hrest2 : rest2 with _ | ⟨c, rest3⟩
  · simp [hvs, hrest, hrest2] at hlen
  have hrest3 : rest3 = [] := by
    simpa [hvs, hrest, hrest2] using hlen
  subst rest3
  let i : Fin P.vertices.length := ⟨0, by omega⟩
  refine ⟨i, ?_⟩
  unfold PolygonEarAt
  have hverts : P.vertices = [a, b, c] := by simp [hvs, hrest, hrest2]
  have harea : 0 < orientR a b c := by
    have hp := hP.2
    rw [hverts, signedArea2R_three] at hp
    exact hp
  constructor
  · -- The cyclic predecessor/current/successor at index zero is c,a,b.
    unfold polygonVertexCCWConvex
    have hcyc : orientR c a b = orientR a b c := by
      calc orientR c a b = orientR b c a := orientR_cyclic b c a
           _ = orientR a b c := orientR_cyclic a b c
    simpa [i, hverts, polygonPrevIndex, polygonNextIndex, hcyc] using harea
  · intro j hjp hji hjn
    have hjval : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
    rcases hjval with h0 | h1 | h2
    · exact False.elim (hji (Fin.ext h0))
    · exact False.elim (hjn (Fin.ext (by
        simp [i, hverts, polygonNextIndex]
        exact h1)))
    · exact False.elim (hjp (Fin.ext (by
        simp [i, hverts, polygonPrevIndex]
        exact h2)))




inductive PolygonEarDecomposition : PolygonLoop → Type
  | triangle {P : PolygonLoop} (hlen : P.vertices.length = 3) :
      PolygonEarDecomposition P
  | step {P : PolygonLoop} (i : Fin P.vertices.length)
      (hlen : 3 < P.vertices.length) (hear : PolygonEarAt P i)
      (rest : PolygonEarDecomposition (erasePolygonVertex P i hlen)) :
      PolygonEarDecomposition P



def EarDiskInductionPrinciple (ClosedDiskPolygon : PolygonLoop → Prop) : Prop :=
  (∀ P : PolygonLoop, P.vertices.length = 3 → ClosedDiskPolygon P) ∧
  (∀ (P : PolygonLoop) (i : Fin P.vertices.length) (hlen : 3 < P.vertices.length),
      PolygonEarAt P i →
      ClosedDiskPolygon (erasePolygonVertex P i hlen) →
      ClosedDiskPolygon P)


def FlatEraseSignedAreaDeltaFormula : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length) (hlen : 3 < P.vertices.length),
    signedArea2R P.vertices -
      signedArea2R (erasePolygonVertex P i hlen).vertices =
    orientR
      (P.vertices[polygonPrevIndex P i])
      (P.vertices[i])
      (P.vertices[polygonNextIndex P i])


def eraseIdxLiftNat (i j : ℕ) : ℕ :=
  if j < i then j else j + 1


def SignedArea2RAuxAppendStep : Prop :=
  ∀ (first prev z : ℝ × ℝ) (xs : List (ℝ × ℝ)),
    signedArea2RAux first prev (xs ++ [z]) =
      signedArea2RAux first prev xs -
        shoelaceTermR (xs.getLastD prev) first +
        shoelaceTermR (xs.getLastD prev) z +
        shoelaceTermR z first



lemma signedArea2RAuxAppendStep_holds :
    SignedArea2RAuxAppendStep := by
  intro first prev z xs
  induction xs generalizing prev with
  | nil =>
      simp [signedArea2RAux]
  | cons x xs ih =>
      simp only [List.cons_append, signedArea2RAux]
      rw [ih x]
      simp only [List.getLastD_cons]
      ring



def erasePolygonIndexLift
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (j : Fin (P.vertices.eraseIdx i).length) :
    Fin P.vertices.length :=
  ⟨eraseIdxLiftNat i j, by
    have hi : (i : ℕ) < P.vertices.length := i.isLt
    have hj : (j : ℕ) < (P.vertices.eraseIdx i).length := j.isLt
    have hlen : (P.vertices.eraseIdx i).length = P.vertices.length - 1 := by
      simp [List.length_eraseIdx, hi]
    unfold eraseIdxLiftNat
    split_ifs <;> omega⟩


lemma signedArea2R_cons_append_single
    (first z : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    signedArea2R ((first :: rest) ++ [z]) =
      signedArea2R (first :: rest) -
        shoelaceTermR (rest.getLastD first) first +
        shoelaceTermR (rest.getLastD first) z +
        shoelaceTermR z first := by
  simpa [signedArea2R] using
    (signedArea2RAuxAppendStep_holds first first z rest)


lemma signedArea2R_triangle (a b c : ℝ × ℝ) :
    signedArea2R [a, b, c] = orientR a b c := by
  simp [signedArea2R, signedArea2RAux, shoelaceTermR, orientR]
  ring



def FlatEraseSignedAreaInteriorCase : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
    (hlen : 3 < P.vertices.length),
    0 < (i : ℕ) →
    (i : ℕ) + 1 < P.vertices.length →
    signedArea2R P.vertices -
      signedArea2R (erasePolygonVertex P i hlen).vertices =
      orientR
        P.vertices[polygonPrevIndex P i]
        P.vertices[i]
        P.vertices[polygonNextIndex P i]


def FlatEraseSignedAreaFirstCase : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
    (hlen : 3 < P.vertices.length),
    (i : ℕ) = 0 →
    signedArea2R P.vertices -
      signedArea2R (erasePolygonVertex P i hlen).vertices =
      orientR
        P.vertices[polygonPrevIndex P i]
        P.vertices[i]
        P.vertices[polygonNextIndex P i]


def FlatEraseSignedAreaLastCase : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
    (hlen : 3 < P.vertices.length),
    (i : ℕ) + 1 = P.vertices.length →
    signedArea2R P.vertices -
      signedArea2R (erasePolygonVertex P i hlen).vertices =
      orientR
        P.vertices[polygonPrevIndex P i]
        P.vertices[i]
        P.vertices[polygonNextIndex P i]


lemma flatEraseSignedAreaDeltaFormula_of_cases
    (hmid : FlatEraseSignedAreaInteriorCase)
    (hfirst : FlatEraseSignedAreaFirstCase)
    (hlast : FlatEraseSignedAreaLastCase) :
    FlatEraseSignedAreaDeltaFormula := by
  intro P i hlen
  by_cases hi0 : (i : ℕ) = 0
  · exact hfirst P i hlen hi0
  · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
    by_cases hilast : (i : ℕ) + 1 = P.vertices.length
    · exact hlast P i hlen hilast
    · have hilt : (i : ℕ) + 1 < P.vertices.length := by
        omega
      exact hmid P i hlen hipos hilt



lemma shoelace_two_edges_sub_direct
    (a b c : ℝ × ℝ) :
    shoelaceTermR a b + shoelaceTermR b c - shoelaceTermR a c =
      orientR a b c := by
  simp [shoelaceTermR, orientR]
  ring



def openShoelaceR : List (ℝ × ℝ) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => shoelaceTermR a b + openShoelaceR (b :: xs)


def OpenShoelaceEraseInterior : Prop :=
  ∀ (xs : List (ℝ × ℝ)) (i : ℕ)
    (_hi0 : 0 < i) (hi1 : i + 1 < xs.length),
    openShoelaceR xs - openShoelaceR (xs.eraseIdx i) =
      orientR (xs[i - 1]'(by omega)) (xs[i]'(by omega)) (xs[i + 1]'hi1)



lemma openShoelace_local_delete
    (pre suf : List (ℝ × ℝ)) (a b c : ℝ × ℝ) :
    openShoelaceR (pre ++ a :: b :: c :: suf) -
      openShoelaceR (pre ++ a :: c :: suf) =
      orientR a b c := by
  induction pre with
  | nil =>
      simp only [List.nil_append, openShoelaceR]
      linarith [shoelace_two_edges_sub_direct a b c]
  | cons x xs ih =>
      cases xs with
      | nil =>
          simp only [List.nil_append, List.cons_append, openShoelaceR]
          linarith [shoelace_two_edges_sub_direct a b c]
      | cons y ys =>
          simp only [List.cons_append, openShoelaceR] at ih ⊢
          linarith [ih]



def SignedAreaEraseHead : Prop :=
  ∀ (a b : ℝ × ℝ) (xs : List (ℝ × ℝ)),
    signedArea2R (a :: b :: xs) -
      signedArea2R (b :: xs) =
      orientR ((b :: xs).getLastD b) a b


def PolygonEarObstructionScoreIndexValid : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length) (p : Nat × ℝ),
    p ∈ polygonEarObstructionScores P i →
    p.1 < P.vertices.length



def EraseInteriorPreservesEndpoints : Prop :=
  ∀ (xs : List (ℝ × ℝ)) (i : ℕ),
    0 < i →
    i + 1 < xs.length →
    (xs.eraseIdx i).head? = xs.head? ∧
    (xs.eraseIdx i).getLast? = xs.getLast?


lemma eraseInteriorPreservesEndpoints_holds : EraseInteriorPreservesEndpoints := by
  intro xs i hi hlast
  constructor
  · cases xs with
    | nil => simp at hlast
    | cons a xs =>
        cases i with
        | zero => omega
        | succ i => simp
  · have hiLt : i < xs.length := by omega
    have hlen : (xs.eraseIdx i).length = xs.length - 1 := by
      simp [List.length_eraseIdx, hiLt]
    simp only [List.getLast?_eq_getElem?]
    rw [hlen, List.getElem?_eraseIdx]
    have hnot : ¬ (xs.length - 1 - 1 < i) := by omega
    simp only [if_neg hnot]
    congr 1
    omega



lemma polygonEarObstructionScoreIndexValid_holds :
    PolygonEarObstructionScoreIndexValid := by
  intro P i p hp
  unfold polygonEarObstructionScores at hp
  simp only [List.mem_map] at hp
  rcases hp with ⟨j, hj, hpair⟩
  have hfst : j.val = p.1 := congrArg Prod.fst hpair
  rw [← hfst]
  exact j.isLt


lemma polygonEarSelectedObstruction_exists_of_ne_nil
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []) :
    ∃ p : Nat × ℝ, polygonEarSelectedObstruction P i = some p := by
  cases hs : polygonEarSelectedObstruction P i with
  | none =>
      exfalso
      exact h ((polygonEarSelectedObstruction_none_iff P i).1 hs)
  | some p =>
      exact ⟨p, rfl⟩


noncomputable def selectedEarObstructionIndex
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []) : Fin P.vertices.length := by
  let p : Nat × ℝ := Classical.choose
    (polygonEarSelectedObstruction_exists_of_ne_nil P i h)
  have hp : polygonEarSelectedObstruction P i = some p :=
    Classical.choose_spec (polygonEarSelectedObstruction_exists_of_ne_nil P i h)
  have hmem : p ∈ polygonEarObstructionScores P i :=
    polygonEarSelectedObstruction_mem P i p hp
  exact ⟨p.1, polygonEarObstructionScoreIndexValid_holds P i p hmem⟩


lemma selectedEarObstructionIndex_mem
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []) :
    selectedEarObstructionIndex P i h ∈ polygonEarInteriorIndices P i := by
  let p : Nat × ℝ := Classical.choose
    (polygonEarSelectedObstruction_exists_of_ne_nil P i h)
  have hp : polygonEarSelectedObstruction P i = some p :=
    Classical.choose_spec (polygonEarSelectedObstruction_exists_of_ne_nil P i h)
  rcases polygonEarSelectedObstruction_index_mem P i p.1 p.2 hp with
    ⟨j, hj, hjval⟩
  have hval : (selectedEarObstructionIndex P i h).val = j.val := by
    dsimp [selectedEarObstructionIndex, p]
    exact hjval.symm
  rw [show selectedEarObstructionIndex P i h = j from Fin.ext hval]
  exact hj



lemma signedArea2RAux_eq_openShoelace
    (first prev : ℝ × ℝ) (xs : List (ℝ × ℝ)) :
    signedArea2RAux first prev xs =
      openShoelaceR (prev :: xs) +
        shoelaceTermR (xs.getLastD prev) first := by
  induction xs generalizing prev with
  | nil =>
      simp [signedArea2RAux, openShoelaceR]
  | cons x xs ih =>
      simp only [signedArea2RAux, openShoelaceR]
      rw [ih x]
      cases xs with
      | nil =>
          simp [openShoelaceR]
      | cons y ys =>
          simp only [List.getLastD_cons]
          ring


lemma signedArea2R_eq_openShoelace
    (first : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    signedArea2R (first :: rest) =
      openShoelaceR (first :: rest) +
        shoelaceTermR (rest.getLastD first) first := by
  simp only [signedArea2R]
  exact signedArea2RAux_eq_openShoelace first first rest



noncomputable def selectedEarReplacementIndex
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []) : Fin P.vertices.length :=
  selectedEarObstructionIndex P i h


lemma signedAreaEraseHead_holds : SignedAreaEraseHead := by
  intro a b xs
  rw [signedArea2R_eq_openShoelace a (b :: xs),
    signedArea2R_eq_openShoelace b xs]
  simp only [openShoelaceR, List.getLastD_cons]
  linarith [shoelace_two_edges_sub_direct (xs.getLastD b) a b]


def SignedAreaEraseLastExposed : Prop :=
  ∀ (first prev last : ℝ × ℝ) (pre : List (ℝ × ℝ)),
    signedArea2R (first :: (pre ++ [prev, last])) -
      signedArea2R (first :: (pre ++ [prev])) =
      orientR prev last first


lemma signedAreaEraseLastExposed_holds : SignedAreaEraseLastExposed := by
  intro first prev last pre
  have h := signedArea2R_cons_append_single first last (pre ++ [prev])
  simp only [List.cons_append, List.append_assoc, List.nil_append] at h
  rw [h]
  have hgl : (pre ++ [prev]).getLastD first = prev := by
    induction pre with
    | nil => rfl
    | cons x xs ih => simpa [List.getLastD] using ih
  rw [hgl]
  linarith [shoelace_two_edges_sub_direct prev last first]



lemma eraseIdx_append_single_last {α : Type*} (xs : List α) (x : α) :
    (xs ++ [x]).eraseIdx xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.length_cons, List.cons_append, List.eraseIdx_cons_succ, ih]


lemma exists_append_pair_of_two_le_length {α : Type*} (xs : List α)
    (h : 2 ≤ xs.length) :
    ∃ pre a b, xs = pre ++ [a, b] := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
      cases xs with
      | nil => simp at h
      | cons y ys =>
          by_cases hy : ys = []
          · subst ys
            exact ⟨[], x, y, rfl⟩
          · have htail : 2 ≤ (y :: ys).length := by
              cases ys with
              | nil => exact absurd rfl hy
              | cons z zs =>
                  simp only [List.length_cons]
                  omega
            rcases ih htail with ⟨pre, a, b, hab⟩
            exact ⟨x :: pre, a, b, by simp only [List.cons_append, hab]⟩


lemma getLastD_cons_eq (a : ℝ × ℝ) (xs : List (ℝ × ℝ)) (d : ℝ × ℝ) :
    (a :: xs).getLastD d = (a :: xs).getLast (by simp) := by
  induction xs generalizing a with
  | nil => rfl
  | cons y ys ih => simpa using ih y


lemma flatEraseSignedAreaFirstCase_holds : FlatEraseSignedAreaFirstCase := by
  intro P i hlen hi
  have hne : P.vertices ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil hne
  have htne : t ≠ [] := by
    intro h; rw [ht, h] at hlen; simp at hlen
  obtain ⟨b, xs, hxs⟩ := List.exists_cons_of_ne_nil htne
  have hv : P.vertices = a :: b :: xs := by rw [ht, hxs]
  have hlp : 0 < P.vertices.length := by omega
  have herase : (erasePolygonVertex P i hlen).vertices = b :: xs := by
    show P.vertices.eraseIdx (i : ℕ) = b :: xs
    rw [hi, hv]; rfl
  have hprevval : (polygonPrevIndex P i : ℕ) = P.vertices.length - 1 := by
    simp only [polygonPrevIndex, hi]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hnextval : (polygonNextIndex P i : ℕ) = 1 := by
    simp only [polygonNextIndex, hi]
    rw [Nat.mod_eq_of_lt (by omega)]
  have hlast : (b :: xs).getLastD b
      = (a :: b :: xs)[(a :: b :: xs).length - 1]'(by simp) := by
    rw [getLastD_cons_eq b xs b,
        ← List.getLast_cons (a := a) (by simp : (b :: xs) ≠ []),
        List.getLast_eq_getElem]
  simp only [Fin.getElem_fin, hi, hprevval, hnextval, herase, hv]
  rw [signedAreaEraseHead_holds a b xs, hlast]
  congr 1


lemma flatEraseSignedAreaLastCase_holds : FlatEraseSignedAreaLastCase := by
  intro P i hlen hi
  have htwo : 2 ≤ P.vertices.length := by omega
  obtain ⟨pre, prev, last, hpre⟩ :=
    exists_append_pair_of_two_le_length P.vertices htwo
  have hprelen : 2 ≤ pre.length := by
    have hl := congrArg List.length hpre
    simp at hl; omega
  obtain ⟨first, mid, hmid⟩ := List.exists_cons_of_ne_nil (l := pre) (by
    intro h; rw [h] at hprelen; simp at hprelen)
  have hv : P.vertices = first :: (mid ++ [prev, last]) := by
    rw [hpre, hmid]; simp
  have hmidlen : mid.length + 3 = P.vertices.length := by
    have hl := congrArg List.length hv; simp at hl; omega
  have hival' : (i : ℕ) = mid.length + 2 := by omega
  have herase : (erasePolygonVertex P i hlen).vertices = first :: (mid ++ [prev]) := by
    show P.vertices.eraseIdx (i : ℕ) = first :: (mid ++ [prev])
    rw [hival', hv,
      show mid ++ [prev, last] = (mid ++ [prev]) ++ [last] by simp,
      List.eraseIdx_cons_succ]
    congr 1
    rw [show mid.length + 1 = (mid ++ [prev]).length by simp]
    exact eraseIdx_append_single_last (mid ++ [prev]) last
  have hprevval' : (polygonPrevIndex P i : ℕ) = mid.length + 1 := by
    have hh : (polygonPrevIndex P i : ℕ)
        = (↑i + P.vertices.length - 1) % P.vertices.length := rfl
    rw [hh, hival', ← hmidlen,
      show mid.length + 2 + (mid.length + 3) - 1
        = (mid.length + 3) + (mid.length + 1) from by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hnextval : (polygonNextIndex P i : ℕ) = 0 := by
    have hh : (polygonNextIndex P i : ℕ) = (↑i + 1) % P.vertices.length := rfl
    rw [hh, hival', ← hmidlen,
      show mid.length + 2 + 1 = mid.length + 3 from by omega, Nat.mod_self]
  have hV0 : (first :: (mid ++ [prev, last]))[0]'(by simp) = first := by simp
  have hVi : (first :: (mid ++ [prev, last]))[mid.length + 2]'(by simp) = last := by
    rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]; simp
  have hVprev : (first :: (mid ++ [prev, last]))[mid.length + 1]'(by simp) = prev := by
    rw [List.getElem_cons_succ, List.getElem_append_right (by omega)]; simp
  simp only [Fin.getElem_fin, hival', hprevval', hnextval, herase, hv]
  rw [signedAreaEraseLastExposed_holds first prev last mid, hV0, hVi, hVprev]


lemma openShoelaceEraseInterior_from_localDelete : OpenShoelaceEraseInterior := by
  intro xs i hi0 hi1
  obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hd0 : i < xs.length := by omega
  have hd1 : i + 1 < xs.length := by omega
  have hd2 : i + 2 < xs.length := by omega
  have edrop : xs.drop i = xs[i]'hd0 :: xs[i+1]'hd1 :: xs[i+2]'hd2 :: xs.drop (i+3) := by
    rw [List.drop_eq_getElem_cons hd0]; congr 1
    rw [List.drop_eq_getElem_cons hd1]; congr 1
    rw [List.drop_eq_getElem_cons hd2]
  have hdecomp : xs =
      xs.take i ++ xs[i]'hd0 :: xs[i+1]'hd1 :: xs[i+2]'hd2 :: xs.drop (i+3) := by
    conv_lhs => rw [← List.take_append_drop i xs, edrop]
  have hdd : xs.drop (i+1+1) = xs[i+2]'hd2 :: xs.drop (i+3) :=
    List.drop_eq_getElem_cons hd2
  have herase : xs.eraseIdx (i+1) =
      xs.take i ++ xs[i]'hd0 :: xs[i+2]'hd2 :: xs.drop (i+3) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_succ_eq_append_getElem hd0, hdd,
        List.append_assoc]
    rfl
  rw [congrArg openShoelaceR hdecomp, congrArg openShoelaceR herase]
  simpa using openShoelace_local_delete (xs.take i) (xs.drop (i+3))
    (xs[i]'hd0) (xs[i+1]'hd1) (xs[i+2]'hd2)


def pointDistSqR (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1)^2 + (p.2 - q.2)^2


lemma openShoelaceEraseInterior_holds : OpenShoelaceEraseInterior :=
  openShoelaceEraseInterior_from_localDelete


lemma orient_segment_affine
    (a b p q : ℝ × ℝ) (t : ℝ) :
    orientR a b ((1-t) • p + t • q) =
      (1-t) * orientR a b p + t * orientR a b q := by
  unfold orientR
  dsimp
  ring


lemma convex_orient_nonneg (a b : ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ | 0 ≤ orientR a b x} := by
  intro p hp q hq u v hu hv huv
  simp only [Set.mem_setOf_eq] at hp hq ⊢
  have hcomb : u • p + v • q = (1 - v) • p + v • q := by
    rw [show (1 : ℝ) - v = u from by linarith]
  rw [hcomb, orient_segment_affine]
  have h1 : (0 : ℝ) ≤ 1 - v := by linarith
  nlinarith [mul_nonneg h1 hp, mul_nonneg hv hq]


lemma pointInTriangleCCW_convex (a b c : ℝ × ℝ) :
    Convex ℝ {x : ℝ × ℝ | pointInTriangleCCW a b c x} := by
  unfold pointInTriangleCCW
  exact (convex_orient_nonneg a b).inter
    ((convex_orient_nonneg b c).inter (convex_orient_nonneg c a))


lemma first_mem_pointInTriangleCCW
    {a b c : ℝ × ℝ} (hccw : 0 ≤ orientR a b c) :
    pointInTriangleCCW a b c a := by
  refine ⟨?_, ?_, ?_⟩
  · have : orientR a b a = 0 := by unfold orientR; ring
    linarith
  · rw [orientR_cyclic]; exact hccw
  · have : orientR c a a = 0 := by unfold orientR; ring
    linarith


lemma second_mem_pointInTriangleCCW
    {a b c : ℝ × ℝ} (hccw : 0 ≤ orientR a b c) :
    pointInTriangleCCW a b c b := by
  refine ⟨?_, ?_, ?_⟩
  · have : orientR a b b = 0 := by unfold orientR; ring
    linarith
  · have : orientR b c b = 0 := by unfold orientR; ring
    linarith
  · have h : orientR c a b = orientR a b c := (orientR_cyclic c a b).symm
    rw [h]; exact hccw


lemma third_mem_pointInTriangleCCW
    {a b c : ℝ × ℝ} (hccw : 0 ≤ orientR a b c) :
    pointInTriangleCCW a b c c := by
  refine ⟨hccw, ?_, ?_⟩
  · have : orientR b c c = 0 := by unfold orientR; ring
    linarith
  · have : orientR c a c = 0 := by unfold orientR; ring
    linarith


lemma convexHull_three_subset_triangle
    {a b c p q r : ℝ × ℝ}
    (hp : pointInTriangleCCW a b c p)
    (hq : pointInTriangleCCW a b c q)
    (hr : pointInTriangleCCW a b c r) :
    convexHull ℝ ({p,q,r} : Set (ℝ × ℝ)) ⊆ {x | pointInTriangleCCW a b c x} := by
  apply convexHull_min
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hq
    · exact hr
  · exact pointInTriangleCCW_convex a b c






def closeTerm (xs : List (ℝ × ℝ)) : ℝ :=
  match xs.head?, xs.getLast? with
  | some a, some z => shoelaceTermR z a
  | _, _ => 0


lemma eraseInterior_head?_eq (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hlast : i + 1 < xs.length) :
    (xs.eraseIdx i).head? = xs.head? := by
  exact (eraseInteriorPreservesEndpoints_holds xs i hi hlast).1


lemma eraseInterior_getLast?_eq (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hlast : i + 1 < xs.length) :
    (xs.eraseIdx i).getLast? = xs.getLast? := by
  exact (eraseInteriorPreservesEndpoints_holds xs i hi hlast).2


lemma polygonPrevIndex_val_of_pos (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi : 0 < i.val) :
    (polygonPrevIndex P i).val = i.val - 1 := by
  have hn : 0 < P.vertices.length := Nat.zero_lt_of_lt i.isLt
  change (i.val + P.vertices.length - 1) % P.vertices.length = i.val - 1
  rw [show i.val + P.vertices.length - 1 = P.vertices.length + (i.val - 1) by omega]
  rw [Nat.add_mod_left, Nat.mod_eq_of_lt]
  omega


lemma polygonPrevIndex_eq_of_pos (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi : 0 < i.val) :
    polygonPrevIndex P i = ⟨i.val - 1, by omega⟩ := by
  apply Fin.ext
  exact polygonPrevIndex_val_of_pos P i hi


lemma polygonNextIndex_val_of_lt (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi1 : i.val + 1 < P.vertices.length) :
    (polygonNextIndex P i).val = i.val + 1 := by
  change (i.val + 1) % P.vertices.length = i.val + 1
  exact Nat.mod_eq_of_lt hi1


lemma polygonNextIndex_eq_of_lt (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi1 : i.val + 1 < P.vertices.length) :
    polygonNextIndex P i = ⟨i.val + 1, hi1⟩ := by
  apply Fin.ext
  exact polygonNextIndex_val_of_lt P i hi1


lemma polygonPrev_vertex_of_pos (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi : 0 < i.val) :
    P.vertices[polygonPrevIndex P i] = P.vertices[i.val - 1]'(by omega) := by
  have h : polygonPrevIndex P i = ⟨i.val - 1, by omega⟩ := polygonPrevIndex_eq_of_pos P i hi
  simp only [h, Fin.getElem_fin]


lemma polygonNext_vertex_of_lt (P : PolygonLoop)
    (i : Fin P.vertices.length) (hi1 : i.val + 1 < P.vertices.length) :
    P.vertices[polygonNextIndex P i] = P.vertices[i.val + 1]'hi1 := by
  have h : polygonNextIndex P i = ⟨i.val + 1, hi1⟩ := polygonNextIndex_eq_of_lt P i hi1
  simp only [h, Fin.getElem_fin]


lemma openShoelace_eraseInterior (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hi1 : i + 1 < xs.length) :
    openShoelaceR xs - openShoelaceR (xs.eraseIdx i) =
      orientR (xs[i-1]'(by omega)) (xs[i]'(by omega)) (xs[i+1]'hi1) := by
  exact openShoelaceEraseInterior_holds xs i hi hi1


theorem signedArea2R_eq_open_add_close (xs : List (ℝ × ℝ)) :
    signedArea2R xs = openShoelaceR xs + closeTerm xs := by
  cases xs with
  | nil => simp [signedArea2R, openShoelaceR, closeTerm]
  | cons a rest =>
    rw [signedArea2R_eq_openShoelace a rest]
    congr 1
    have hgl : ∀ (b : ℝ × ℝ) (l : List (ℝ × ℝ)),
        (b :: l).getLast? = some (l.getLastD b) := by
      intro b l
      induction l generalizing b with
      | nil => rfl
      | cons c l ih => rw [List.getLast?_cons_cons, ih, List.getLastD_cons]
    rw [closeTerm]
    simp only [List.head?_cons, hgl a rest]


theorem signedArea2R_sub_eq (xs ys : List (ℝ × ℝ)) :
    signedArea2R xs - signedArea2R ys =
      (openShoelaceR xs - openShoelaceR ys) +
      (closeTerm xs - closeTerm ys) := by
  rw [signedArea2R_eq_open_add_close, signedArea2R_eq_open_add_close]
  ring


lemma closeTerm_eraseInterior (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hi1 : i + 1 < xs.length) :
    closeTerm (xs.eraseIdx i) = closeTerm xs := by
  unfold closeTerm
  rw [eraseInterior_head?_eq xs i hi hi1,
      eraseInterior_getLast?_eq xs i hi hi1]


theorem signedArea2R_eraseInterior_sub_eq_open
    (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hi1 : i + 1 < xs.length) :
    signedArea2R xs - signedArea2R (xs.eraseIdx i) =
      openShoelaceR xs - openShoelaceR (xs.eraseIdx i) := by
  rw [signedArea2R_sub_eq]
  rw [closeTerm_eraseInterior xs i hi hi1]
  ring


theorem signedArea2R_eraseIdx_interior
    (xs : List (ℝ × ℝ)) (i : ℕ)
    (hi : 0 < i) (hi1 : i + 1 < xs.length) :
    signedArea2R xs - signedArea2R (xs.eraseIdx i) =
      orientR (xs[i-1]'(by omega)) (xs[i]'(by omega)) (xs[i+1]'hi1) := by
  rw [signedArea2R_eraseInterior_sub_eq_open xs i hi hi1]
  exact openShoelace_eraseInterior xs i hi hi1


theorem polygon_signedArea2R_eraseInterior_raw
    (P : PolygonLoop) (i : Fin P.vertices.length)
    (hlen : 3 < P.vertices.length)
    (hi : 0 < i.val) (hi1 : i.val + 1 < P.vertices.length) :
    signedArea2R P.vertices - signedArea2R (erasePolygonVertex P i hlen).vertices =
      orientR
        (P.vertices[i.val-1]'(by omega))
        (P.vertices[i.val]'i.isLt)
        (P.vertices[i.val+1]'hi1) := by
  change signedArea2R P.vertices - signedArea2R (P.vertices.eraseIdx i.val) = _
  exact signedArea2R_eraseIdx_interior P.vertices i.val hi hi1


theorem flatEraseSignedAreaInteriorCase_holds : FlatEraseSignedAreaInteriorCase := by
  intro P i hlen hi hi1
  have hraw := polygon_signedArea2R_eraseInterior_raw P i hlen hi hi1
  rw [polygonPrev_vertex_of_pos P i hi,
      polygonNext_vertex_of_lt P i hi1]
  simpa using hraw


theorem eraseIdxLiftNat_of_lt {i j : ℕ} (h : j < i) :
    eraseIdxLiftNat i j = j := by simp [eraseIdxLiftNat, h]


theorem eraseIdxLiftNat_of_ge {i j : ℕ} (h : i ≤ j) :
    eraseIdxLiftNat i j = j + 1 := by
  simp [eraseIdxLiftNat, Nat.not_lt.mpr h]


def eraseIdxUnliftNat (i k : ℕ) : ℕ := if k < i then k else k - 1


theorem eraseIdxUnlift_lift (i j : ℕ) :
    eraseIdxUnliftNat i (eraseIdxLiftNat i j) = j := by
  unfold eraseIdxUnliftNat
  by_cases hji : j < i
  · rw [eraseIdxLiftNat_of_lt hji]
    simp [hji]
  · have hij : i ≤ j := Nat.le_of_not_gt hji
    rw [eraseIdxLiftNat_of_ge hij]
    have hnot : ¬ j + 1 < i := by omega
    simp [hnot]


@[simp] theorem polygonNextIndex_val
    (P : PolygonLoop) (j : Fin P.vertices.length) :
    (polygonNextIndex P j).val = (j.val + 1) % P.vertices.length := rfl


lemma eraseIdxLiftNat_injective (i : ℕ) : Function.Injective (eraseIdxLiftNat i) := by
  intro a b hab
  exact eraseIdxUnlift_lift i a ▸ eraseIdxUnlift_lift i b ▸ congrArg (eraseIdxUnliftNat i) hab


theorem flatEraseSignedAreaDeltaFormula_holds : FlatEraseSignedAreaDeltaFormula := by
  exact flatEraseSignedAreaDeltaFormula_of_cases
    flatEraseSignedAreaInteriorCase_holds
    flatEraseSignedAreaFirstCase_holds
    flatEraseSignedAreaLastCase_holds



theorem mod_pred (n j : ℕ) (hn : 0 < n) (hj0 : 0 < j) (hj : j < n) :
    (j + n - 1) % n = j - 1 := by
  have hsum : j + n - 1 = (j - 1) + n := by omega
  rw [hsum, Nat.add_mod]
  have hjlt : j - 1 < n := by omega
  simp [Nat.mod_eq_of_lt hjlt]


theorem polygonNextIndex_piecewise
    (P : PolygonLoop) (j : Fin P.vertices.length) :
    (polygonNextIndex P j).val =
      if j.val + 1 = P.vertices.length then 0 else j.val + 1 := by
  have hn : 0 < P.vertices.length := Nat.zero_lt_of_lt j.isLt
  rw [polygonNextIndex_val]
  by_cases hlast : j.val + 1 = P.vertices.length
  · simp [hlast]
  · have hle : j.val + 1 ≤ P.vertices.length := by omega
    have hlt : j.val + 1 < P.vertices.length := lt_of_le_of_ne hle hlast
    simp [hlast, Nat.mod_eq_of_lt hlt]


@[simp] theorem polygonPrevIndex_val
    (P : PolygonLoop) (j : Fin P.vertices.length) :
    (polygonPrevIndex P j).val =
      (j.val + P.vertices.length - 1) % P.vertices.length := rfl

theorem polygonPrevIndex_piecewise
    (P : PolygonLoop) (j : Fin P.vertices.length) :
    (polygonPrevIndex P j).val =
      if j.val = 0 then P.vertices.length - 1 else j.val - 1 := by
  have hn : 0 < P.vertices.length := Nat.zero_lt_of_lt j.isLt
  rw [polygonPrevIndex_val]
  by_cases hj0 : j.val = 0
  · rw [if_pos hj0, hj0]
    simp only [Nat.zero_add]
    have hlt : P.vertices.length - 1 < P.vertices.length := by omega
    exact Nat.mod_eq_of_lt hlt
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    rw [if_neg hj0]
    exact mod_pred P.vertices.length j.val hn hjpos j.isLt


lemma eraseIdxLiftNat_lt {m i j : ℕ}
    (hi : i < m) (hj : j < m - 1) :
    eraseIdxLiftNat i j < m := by
  unfold eraseIdxLiftNat
  split_ifs with h
  · omega
  · omega


def det (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1


def SelectedObstructionPairMax : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []),
    ∃ p : Nat × ℝ,
      polygonEarSelectedObstruction P i = some p ∧
      (∀ z ∈ polygonEarObstructionScores P i, z.2 ≤ p.2) ∧
      p ∈ polygonEarObstructionScores P i


theorem selectedObstructionPairMax_holds :
    SelectedObstructionPairMax := by
  intro P i h
  rcases polygonEarSelectedObstruction_exists_of_ne_nil P i h with ⟨p, hp⟩
  refine ⟨p, hp, ?_, polygonEarSelectedObstruction_mem P i p hp⟩
  exact firstArgmaxReal_some_is_max hp


def SelectedPairPackage : Prop :=
  ∀ (P : PolygonLoop) (i : Fin P.vertices.length)
    (h : polygonEarObstructionScores P i ≠ []),
    ∃ p : Nat × ℝ,
      polygonEarSelectedObstruction P i = some p ∧
      p ∈ polygonEarObstructionScores P i ∧
      ∀ z ∈ polygonEarObstructionScores P i, z.2 ≤ p.2


theorem selectedPairPackage_holds : SelectedPairPackage := by
  intro P i h
  rcases selectedObstructionPairMax_holds P i h with
    ⟨p,hp,hmax,hmem⟩
  exact ⟨p,hp,hmem,hmax⟩


lemma eraseIdxLiftNat_strictMono (i : ℕ) : StrictMono (eraseIdxLiftNat i) := by
  intro a b hab
  by_cases ha : a < i
  · rw [eraseIdxLiftNat_of_lt ha]
    by_cases hb : b < i
    · rw [eraseIdxLiftNat_of_lt hb]
      exact hab
    · rw [eraseIdxLiftNat_of_ge (by omega)]
      omega
  · rw [eraseIdxLiftNat_of_ge (by omega)]
    have hb : i ≤ b := by omega
    rw [eraseIdxLiftNat_of_ge hb]
    omega


lemma eraseIdxLiftNat_mono (i : ℕ) : Monotone (eraseIdxLiftNat i) :=
  (eraseIdxLiftNat_strictMono i).monotone


lemma eraseIdxLiftNat_le_iff (i a b : ℕ) :
    eraseIdxLiftNat i a ≤ eraseIdxLiftNat i b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hab
    have hba : b < a := Nat.lt_of_not_ge hab
    exact (not_lt_of_ge h) (eraseIdxLiftNat_strictMono i hba)
  · exact fun h => eraseIdxLiftNat_mono i h


lemma eraseIdxLiftNat_lt_iff {i a b : ℕ} :
    eraseIdxLiftNat i a < eraseIdxLiftNat i b ↔ a < b := by
  constructor
  · intro h
    by_contra hab
    have hba : b ≤ a := Nat.le_of_not_gt hab
    have := eraseIdxLiftNat_mono i hba
    omega
  · intro h
    exact eraseIdxLiftNat_strictMono i h


theorem succ_mod_lt {L n : ℕ} (h : L < n) :
    (L + 1) % n = if L + 1 = n then 0 else L + 1 := by
  by_cases he : L + 1 = n
  · rw [if_pos he, he, Nat.mod_self]
  · rw [if_neg he, Nat.mod_eq_of_lt (by omega)]


theorem pred_mod_lt {L n : ℕ} (hn : 0 < n) (h : L < n) :
    (L + n - 1) % n = if L = 0 then n - 1 else L - 1 := by
  by_cases he : L = 0
  · rw [if_pos he, he, show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [if_neg he, show L + n - 1 = (L - 1) + 1 * n by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]


theorem polygonNext_polygonPrev (P : PolygonLoop) (x : Fin P.vertices.length) :
    polygonNextIndex P (polygonPrevIndex P x) = x := by
  apply Fin.ext
  show ((x.val + P.vertices.length - 1) % P.vertices.length + 1) % P.vertices.length = x.val
  rw [pred_mod_lt (Nat.zero_lt_of_lt x.isLt) x.isLt]
  by_cases h : x.val = 0
  · rw [h, if_pos rfl, show P.vertices.length - 1 + 1 = P.vertices.length by omega, Nat.mod_self]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]; omega


theorem eraseLiftSuccMerged (n i j : ℕ) (hn : 3 < n) (hi : i < n) (hj : j < n - 1)
    (hmerge : i = (eraseIdxLiftNat i j + 1) % n) :
    eraseIdxLiftNat i ((j + 1) % (n - 1)) = (i + 1) % n := by
  have hLlt : eraseIdxLiftNat i j < n := eraseIdxLiftNat_lt hi hj
  rw [succ_mod_lt hLlt] at hmerge
  by_cases hjmax : j = n - 2
  · subst hjmax
    rw [show (n - 2 + 1) % (n - 1) = 0 by rw [show n - 2 + 1 = n - 1 by omega, Nat.mod_self]]
    rw [succ_mod_lt hi]; simp only [eraseIdxLiftNat] at hmerge ⊢; split_ifs at hmerge ⊢ <;> omega
  · rw [Nat.mod_eq_of_lt (show j + 1 < n - 1 by omega), succ_mod_lt hi]
    simp only [eraseIdxLiftNat] at hmerge ⊢; split_ifs at hmerge ⊢ <;> omega


theorem adjacent_iff_next (Q : PolygonLoop) (a b : Fin Q.vertices.length) :
    polygonEdgesAdjacent Q a b ↔ a = b ∨ polygonNextIndex Q a = b ∨ polygonNextIndex Q b = a := by
  unfold polygonEdgesAdjacent
  rw [show ((a.val + 1) % Q.vertices.length = b.val) ↔ (polygonNextIndex Q a = b) from by
        rw [Fin.ext_iff, polygonNextIndex_val],
      show ((b.val + 1) % Q.vertices.length = a.val) ↔ (polygonNextIndex Q b = a) from by
        rw [Fin.ext_iff, polygonNextIndex_val]]


theorem polygonPrev_polygonNext (P : PolygonLoop) (x : Fin P.vertices.length) :
    polygonPrevIndex P (polygonNextIndex P x) = x := by
  apply Fin.ext
  show ((x.val + 1) % P.vertices.length + P.vertices.length - 1) % P.vertices.length = x.val
  rw [succ_mod_lt x.isLt]
  by_cases h : x.val + 1 = P.vertices.length
  · rw [if_pos h, show 0 + P.vertices.length - 1 = P.vertices.length - 1 by omega,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, show x.val + 1 + P.vertices.length - 1 = x.val + 1 * P.vertices.length by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]


theorem eraseLift_next_merged
    (P : PolygonLoop) (i : Fin P.vertices.length) (hlen : 3 < P.vertices.length)
    (e : Fin (erasePolygonVertex P i hlen).vertices.length)
    (hm : i = polygonNextIndex P (erasePolygonIndexLift P i e)) :
    erasePolygonIndexLift P i (polygonNextIndex (erasePolygonVertex P i hlen) e)
      = polygonNextIndex P i := by
  have hEL : (erasePolygonVertex P i hlen).vertices.length = P.vertices.length - 1 := by
    simp [erasePolygonVertex, List.length_eraseIdx, i.isLt]
  have hj : (e : ℕ) < P.vertices.length - 1 := hEL ▸ e.isLt
  have hmv : (i : ℕ) = (eraseIdxLiftNat i e + 1) % P.vertices.length := by
    have := congrArg Fin.val hm; rwa [polygonNextIndex_val] at this
  have hmod : ((e : ℕ) + 1) % (erasePolygonVertex P i hlen).vertices.length
      = ((e : ℕ) + 1) % (P.vertices.length - 1) :=
    congrArg (fun m => ((e : ℕ) + 1) % m) hEL
  apply Fin.ext
  show eraseIdxLiftNat (i : ℕ) (((e : ℕ) + 1) % (erasePolygonVertex P i hlen).vertices.length)
    = ((i : ℕ) + 1) % P.vertices.length
  rw [hmod]
  exact eraseLiftSuccMerged P.vertices.length i e hlen i.isLt hj hmv


theorem lift_inj (P : PolygonLoop) (i : Fin P.vertices.length) (hlen : 3 < P.vertices.length)
    {e f : Fin (erasePolygonVertex P i hlen).vertices.length}
    (h : erasePolygonIndexLift P i e = erasePolygonIndexLift P i f) : e = f :=
  Fin.ext (eraseIdxLiftNat_injective i (congrArg Fin.val h))


















end Foundations.PolygonGeometry.Core
