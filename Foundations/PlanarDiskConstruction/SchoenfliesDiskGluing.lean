import Mathlib
import Foundations.Homology.SingularChains
import Foundations.Homology.SingularHomologyFunctoriality
import Foundations.Homology.PrismHomotopyInvariance
import Foundations.Homology.BarycentricSubdivision
import Foundations.Homology.RelativeHomologyExcision
import Foundations.Homology.ExcisionSupportBundles
import Foundations.Homology.UnionIntersectionHomology
import Foundations.Homology.ReducedHomologyComponents
import Foundations.PolygonGeometry.Core
import Foundations.Homology.SphereHomology

namespace Foundations.PlanarDiskConstruction.SchoenfliesDiskGluing
open Foundations.Homology.SingularChains
open Foundations.Homology.SingularHomologyFunctoriality
open Foundations.Homology.PrismHomotopyInvariance
open Foundations.Homology.BarycentricSubdivision
open Foundations.Homology.RelativeHomologyExcision
open Foundations.Homology.ExcisionSupportBundles
open Foundations.Homology.UnionIntersectionHomology
open Foundations.Homology.ReducedHomologyComponents
open Foundations.PolygonGeometry.Core
open Foundations.Homology.SphereHomology
open Classical Set Metric Topology

variable {X : Type*} [TopologicalSpace X]

open Set

abbrev QPt := ℚ × ℚ

def qOrient (a b c : QPt) : ℚ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def qPointInTriangleCCW (a b c p : QPt) : Prop :=
  0 ≤ qOrient a b p ∧ 0 ≤ qOrient b c p ∧ 0 ≤ qOrient c a p

instance (a b c p : QPt) : Decidable (qPointInTriangleCCW a b c p) := by
  unfold qPointInTriangleCCW; infer_instance

def qToR (p : QPt) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem qOrient_cast (a b c : QPt) :
    (qOrient a b c : ℝ) = orientR (qToR a) (qToR b) (qToR c) := by
  simp only [qOrient, orientR, qToR, Prod.fst, Prod.snd]
  push_cast
  ring

theorem qPointInTriangleCCW_iff (a b c p : QPt) :
    qPointInTriangleCCW a b c p
      ↔ pointInTriangleCCW (qToR a) (qToR b) (qToR c) (qToR p) := by
  unfold qPointInTriangleCCW pointInTriangleCCW
  rw [← qOrient_cast, ← qOrient_cast, ← qOrient_cast]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩

/-- Decidability of the real CCW predicate on rational-coordinate inputs, transported
computably — this is what lets a rational polygon avoid `Classical.propDecidable`. -/
def decidable_pointInTriangleCCW_of_rat (a b c p : QPt) :
    Decidable (pointInTriangleCCW (qToR a) (qToR b) (qToR c) (qToR p)) :=
  decidable_of_iff (qPointInTriangleCCW a b c p) (qPointInTriangleCCW_iff a b c p)

def qPrev (len i : Nat) : Nat := (i + len - 1) % len
def qNext (len i : Nat) : Nat := (i + 1) % len

def qEarInteriorIndices (vs : List QPt) (i : Nat) : List Nat :=
  (List.range vs.length).filter (fun j =>
    decide (j ≠ qPrev vs.length i ∧ j ≠ i ∧ j ≠ qNext vs.length i) &&
    decide (qPointInTriangleCCW
      (vs.getD (qPrev vs.length i) (0,0)) (vs.getD i (0,0))
      (vs.getD (qNext vs.length i) (0,0)) (vs.getD j (0,0))))

def qConvexVertex (vs : List QPt) (i : Nat) : Bool :=
  decide (0 < qOrient (vs.getD (qPrev vs.length i) (0,0)) (vs.getD i (0,0))
    (vs.getD (qNext vs.length i) (0,0)))

def qIsEar (vs : List QPt) (i : Nat) : Bool :=
  qConvexVertex vs i && (qEarInteriorIndices vs i == [])


open Set

def GluedDisksAreDisk : Prop :=
  ∀ (S T : Set (ℝ × ℝ)),
    Nonempty (S ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) →
    Nonempty (T ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) →
    (∃ p q : ℝ × ℝ, p ≠ q ∧ S ∩ T = segment ℝ p q) →
    Nonempty ((S ∪ T : Set (ℝ × ℝ)) ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)

/-- The ear-glue step for two triangle regions sharing exactly the edge `b c`. -/
theorem earGlue_step_of_model (hglue : GluedDisksAreDisk)
    {a b c d : ℝ × ℝ}
    (hT : 0 < orientR a b c)
    (hbase : Nonempty
      ({x | pointInTriangleCCW b c d x} ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1))
    (hshare : {x | pointInTriangleCCW a b c x} ∩ {x | pointInTriangleCCW b c d x}
      = segment ℝ b c)
    (hbc : b ≠ c) :
    Nonempty
      (({x | pointInTriangleCCW a b c x} ∪ {x | pointInTriangleCCW b c d x}
        : Set (ℝ × ℝ)) ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1) :=
  hglue _ _ (triangleRegion_homeomorph_closedBall hT) hbase ⟨b, c, hbc, hshare⟩

/-- Compactness is preserved by the union (the easy invariant). -/
theorem glued_triangleRegions_isCompact {a b c d : ℝ × ℝ}
    (hT : 0 < orientR a b c) (hT' : 0 < orientR b c d) :
    IsCompact ({x | pointInTriangleCCW a b c x} ∪ {x | pointInTriangleCCW b c d x}
      : Set (ℝ × ℝ)) := by
  have h1 : IsCompact {x : ℝ × ℝ | pointInTriangleCCW a b c x} := by
    rw [triangleRegion_eq_convexHull hT]
    exact (((Set.finite_singleton c).insert b).insert a).isCompact_convexHull (𝕜 := ℝ)
  have h2 : IsCompact {x : ℝ × ℝ | pointInTriangleCCW b c d x} := by
    rw [triangleRegion_eq_convexHull hT']
    exact (((Set.finite_singleton d).insert c).insert b).isCompact_convexHull (𝕜 := ℝ)
  exact h1.union h2



/-! ### Canonical ear-glue: two triangles across a horizontal seam ≃ₜ disk

Explicit `hinge`/`unhinge` affine charts; no convexity of the union assumed.
(Authored in the kitchen sink; checked and promoted.) -/

abbrev StandardDisk := Metric.closedBall (0 : ℝ × ℝ) 1

namespace SegmentAttachment


/-! A straight seam admits explicit affine charts on its two sides.
The vertical map below rescales the two half-planes separately. Its inverse
is given by reciprocal scales, with no selection of a witness.
-/

noncomputable def height (h k y : ℝ) : ℝ :=
  h * max y 0 - k * max (-y) 0

noncomputable def shift (a d y : ℝ) : ℝ :=
  a * max y 0 + d * max (-y) 0

theorem height_nonneg_branch (h k : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    height h k y = h * y := by
  simp [height, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]

theorem height_nonpos_branch (h k : ℝ) {y : ℝ} (hy : y ≤ 0) :
    height h k y = k * y := by
  simp [height, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]

theorem shift_nonneg_branch (a d : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    shift a d y = a * y := by
  simp [shift, max_eq_left hy, max_eq_right (neg_nonpos.mpr hy)]

theorem shift_nonpos_branch (a d : ℝ) {y : ℝ} (hy : y ≤ 0) :
    shift a d y = -(d * y) := by
  simp [shift, max_eq_right hy, max_eq_left (neg_nonneg.mpr hy)]

theorem height_continuous (h k : ℝ) : Continuous (height h k) := by
  unfold height
  fun_prop

theorem shift_continuous (a d : ℝ) : Continuous (shift a d) := by
  unfold shift
  fun_prop

theorem height_nonneg {h k y : ℝ} (hh : 0 < h) (hy : 0 ≤ y) :
    0 ≤ height h k y := by
  rw [height_nonneg_branch h k hy]
  exact mul_nonneg hh.le hy

theorem height_nonpos {h k y : ℝ} (hk : 0 < k) (hy : y ≤ 0) :
    height h k y ≤ 0 := by
  rw [height_nonpos_branch h k hy]
  exact mul_nonpos_of_nonneg_of_nonpos hk.le hy

theorem height_inv_left {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (y : ℝ) :
    height h⁻¹ k⁻¹ (height h k y) = y := by
  by_cases hy : 0 ≤ y
  · rw [height_nonneg_branch _ _ (height_nonneg hh hy),
      height_nonneg_branch _ _ hy]
    simp [ne_of_gt hh]
  · have hy' : y ≤ 0 := (lt_of_not_ge hy).le
    rw [height_nonpos_branch _ _ (height_nonpos hk hy'),
      height_nonpos_branch _ _ hy']
    simp [ne_of_gt hk]

theorem height_inv_right {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (y : ℝ) :
    height h k (height h⁻¹ k⁻¹ y) = y := by
  simpa only [inv_inv] using height_inv_left (inv_pos.mpr hh) (inv_pos.mpr hk) y

/-- Both the horizontal shear and the normal rescaling vanish on the seam. -/
noncomputable def hinge (l a d h k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (l * p.1 + shift a d p.2, height h k p.2)

noncomputable def unhinge (l a d h k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let y := height h⁻¹ k⁻¹ p.2
  ((p.1 - shift a d y) / l, y)

theorem hinge_continuous (l a d h k : ℝ) : Continuous (hinge l a d h k) := by
  unfold hinge shift height
  fun_prop

theorem unhinge_continuous (l a d h k : ℝ) : Continuous (unhinge l a d h k) := by
  unfold unhinge shift height
  fun_prop

theorem unhinge_hinge {l h k : ℝ} (hl : l ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (a d : ℝ) (p : ℝ × ℝ) :
    unhinge l a d h k (hinge l a d h k p) = p := by
  apply Prod.ext
  · change (l * p.1 + shift a d p.2 -
        shift a d (height h⁻¹ k⁻¹ (height h k p.2))) / l = p.1
    rw [height_inv_left hh hk]
    field_simp
    ring
  · exact height_inv_left hh hk p.2

theorem hinge_unhinge {l h k : ℝ} (hl : l ≠ 0) (hh : 0 < h) (hk : 0 < k)
    (a d : ℝ) (p : ℝ × ℝ) :
    hinge l a d h k (unhinge l a d h k p) = p := by
  apply Prod.ext
  · change l * ((p.1 - shift a d (height h⁻¹ k⁻¹ p.2)) / l) +
        shift a d (height h⁻¹ k⁻¹ p.2) = p.1
    field_simp
    ring
  · exact height_inv_right hh hk p.2

/-- An ambient plane homeomorphism; it need not preserve convexity across the seam. -/
noncomputable def hingeHomeomorph {l h k : ℝ}
    (hl : l ≠ 0) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := hinge l a d h k
  invFun := unhinge l a d h k
  left_inv := unhinge_hinge hl hh hk a d
  right_inv := hinge_unhinge hl hh hk a d
  continuous_toFun := hinge_continuous l a d h k
  continuous_invFun := unhinge_continuous l a d h k

theorem hinge_seam (l a d h k t : ℝ) :
    hinge l a d h k (t, 0) = (l * t, 0) := by
  simp [hinge, height, shift]

theorem hinge_upper_vertex (l a d h k : ℝ) :
    hinge l a d h k (0, 1) = (a, h) := by
  norm_num [hinge, height, shift]

theorem hinge_lower_vertex (l a d h k : ℝ) :
    hinge l a d h k (0, -1) = (d, -k) := by
  norm_num [hinge, height, shift]

/-! The two reference triangles share the horizontal unit segment. Their
union is itself a nondegenerate triangle; the middle point of its vertical
edge becomes the potentially reentrant vertex after applying `hinge`.
-/

def upperReference : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

def lowerReference : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.1 - p.2 ≤ 1}

def upperTriangle (l a h : ℝ) : Set (ℝ × ℝ) :=
  {p | pointInTriangleCCW (a, h) (0, 0) (l, 0) p}

def lowerTriangle (l d k : ℝ) : Set (ℝ × ℝ) :=
  {p | pointInTriangleCCW (0, 0) (d, -k) (l, 0) p}

theorem height_nonneg_iff {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (y : ℝ) :
    0 ≤ height h k y ↔ 0 ≤ y := by
  constructor
  · intro hy
    have hi := height_nonneg (k := k⁻¹) (inv_pos.mpr hh) hy
    rwa [height_inv_left hh hk] at hi
  · exact height_nonneg hh

theorem height_nonpos_iff {h k : ℝ} (hh : 0 < h) (hk : 0 < k) (y : ℝ) :
    height h k y ≤ 0 ↔ y ≤ 0 := by
  constructor
  · intro hy
    have hi := height_nonpos (h := h⁻¹) (inv_pos.mpr hk) hy
    rwa [height_inv_left hh hk] at hi
  · exact height_nonpos hk

theorem hinge_upper_formula (l a d h k : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    hinge l a d h k p = (l * p.1 + a * p.2, h * p.2) := by
  simp only [hinge, shift_nonneg_branch a d hp, height_nonneg_branch h k hp]

theorem hinge_lower_formula (l a d h k : ℝ) {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    hinge l a d h k p = (l * p.1 - d * p.2, k * p.2) := by
  simp only [hinge, shift_nonpos_branch a d hp, height_nonpos_branch h k hp,
    sub_eq_add_neg]

theorem upper_branch_membership {l h : ℝ} (hl : 0 < l) (hh : 0 < h)
    (a d k : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.2) :
    hinge l a d h k p ∈ upperTriangle l a h ↔ p ∈ upperReference := by
  rw [hinge_upper_formula l a d h k hp]
  have h₁ : orientR (a, h) (0, 0) (l * p.1 + a * p.2, h * p.2) =
      (l * h) * p.1 := by dsimp [orientR]; ring
  have h₂ : orientR (0, 0) (l, 0) (l * p.1 + a * p.2, h * p.2) =
      (l * h) * p.2 := by dsimp [orientR]; ring
  have h₃ : orientR (l, 0) (a, h) (l * p.1 + a * p.2, h * p.2) =
      (l * h) * (1 - p.1 - p.2) := by dsimp [orientR]; ring
  change (0 ≤ orientR (a, h) (0, 0) _ ∧
    0 ≤ orientR (0, 0) (l, 0) _ ∧ 0 ≤ orientR (l, 0) (a, h) _) ↔ _
  rw [h₁, h₂, h₃]
  simp only [mul_nonneg_iff_of_pos_left (mul_pos hl hh)]
  change (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2) ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1)
  constructor <;> rintro ⟨hx, hy, hs⟩ <;> exact ⟨hx, hy, by linarith⟩

theorem lower_branch_membership {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    (a d h : ℝ) {p : ℝ × ℝ} (hp : p.2 ≤ 0) :
    hinge l a d h k p ∈ lowerTriangle l d k ↔ p ∈ lowerReference := by
  rw [hinge_lower_formula l a d h k hp]
  have h₁ : orientR (0, 0) (d, -k) (l * p.1 - d * p.2, k * p.2) =
      (l * k) * p.1 := by dsimp [orientR]; ring
  have h₂ : orientR (d, -k) (l, 0) (l * p.1 - d * p.2, k * p.2) =
      (l * k) * (1 - p.1 + p.2) := by dsimp [orientR]; ring
  have h₃ : orientR (l, 0) (0, 0) (l * p.1 - d * p.2, k * p.2) =
      (l * k) * (-p.2) := by dsimp [orientR]; ring
  change (0 ≤ orientR (0, 0) (d, -k) _ ∧
    0 ≤ orientR (d, -k) (l, 0) _ ∧ 0 ≤ orientR (l, 0) (0, 0) _) ↔ _
  rw [h₁, h₂, h₃]
  simp only [mul_nonneg_iff_of_pos_left (mul_pos hl hk)]
  change (0 ≤ p.1 ∧ 0 ≤ 1 - p.1 + p.2 ∧ 0 ≤ -p.2) ↔
    (0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.1 - p.2 ≤ 1)
  constructor <;> rintro ⟨hx, hy, hs⟩ <;>
    exact ⟨hx, by linarith, by linarith⟩

theorem hinge_upper_preimage {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) (p : ℝ × ℝ) :
    hinge l a d h k p ∈ upperTriangle l a h ↔ p ∈ upperReference := by
  constructor
  · intro hp
    have hs : 0 ≤ l * height h k p.2 := by
      simpa [orientR, hinge] using hp.2.1
    have hy := (height_nonneg_iff hh hk p.2).mp
      ((mul_nonneg_iff_of_pos_left hl).mp hs)
    exact (upper_branch_membership hl hh a d k hy).mp hp
  · intro hp
    exact (upper_branch_membership hl hh a d k hp.2.1).mpr hp

theorem hinge_lower_preimage {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) (p : ℝ × ℝ) :
    hinge l a d h k p ∈ lowerTriangle l d k ↔ p ∈ lowerReference := by
  constructor
  · intro hp
    have hs : 0 ≤ -l * height h k p.2 := by
      simpa [orientR, hinge] using hp.2.2
    have hn : height h k p.2 ≤ 0 := by nlinarith
    have hy := (height_nonpos_iff hh hk p.2).mp hn
    exact (lower_branch_membership hl hk a d h hy).mp hp
  · intro hp
    exact (lower_branch_membership hl hk a d h hp.2.1).mpr hp

theorem hinge_upper_image {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    hinge l a d h k '' upperReference = upperTriangle l a h := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hinge_upper_preimage hl hh hk a d p).mpr hp
  · intro hz
    refine ⟨unhinge l a d h k z, ?_, hinge_unhinge (ne_of_gt hl) hh hk a d z⟩
    apply (hinge_upper_preimage hl hh hk a d _).mp
    rwa [hinge_unhinge (ne_of_gt hl) hh hk a d]

theorem hinge_lower_image {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    hinge l a d h k '' lowerReference = lowerTriangle l d k := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hinge_lower_preimage hl hh hk a d p).mpr hp
  · intro hz
    refine ⟨unhinge l a d h k z, ?_, hinge_unhinge (ne_of_gt hl) hh hk a d z⟩
    apply (hinge_lower_preimage hl hh hk a d _).mp
    rwa [hinge_unhinge (ne_of_gt hl) hh hk a d]

theorem reference_union :
    upperReference ∪ lowerReference =
      {p : ℝ × ℝ | pointInTriangleCCW (0, 1) (0, -1) (1, 0) p} := by
  ext p
  have ht : pointInTriangleCCW (0, 1) (0, -1) (1, 0) p ↔
      0 ≤ p.1 ∧ p.1 - p.2 ≤ 1 ∧ p.1 + p.2 ≤ 1 := by
    dsimp [pointInTriangleCCW, orientR]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  rw [Set.mem_ofPred_eq, ht]
  change ((0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1) ∨
    (0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p.1 - p.2 ≤ 1)) ↔ _
  constructor
  · rintro (⟨hx, hy, hs⟩ | ⟨hx, hy, hs⟩)
    · exact ⟨hx, by linarith, hs⟩
    · exact ⟨hx, hs, by linarith⟩
  · rintro ⟨hx, hm, hp⟩
    rcases le_total 0 p.2 with hy | hy
    · exact Or.inl ⟨hx, hy, hp⟩
    · exact Or.inr ⟨hx, hy, hm⟩

theorem reference_is_disk :
    Nonempty ((upperReference ∪ lowerReference : Set (ℝ × ℝ)) ≃ₜ StandardDisk) := by
  rw [reference_union]
  exact triangleRegion_homeomorph_closedBall
    (by norm_num [orientR])

theorem hinge_union_image {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    hinge l a d h k '' (upperReference ∪ lowerReference) =
      upperTriangle l a h ∪ lowerTriangle l d k := by
  rw [Set.image_union, hinge_upper_image hl hh hk a d, hinge_lower_image hl hh hk a d]

/-- The complete gluing theorem for two triangles on opposite sides of a
horizontal segment. No convexity of their union is required. -/
theorem opposite_triangles_is_disk {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    Nonempty ((upperTriangle l a h ∪ lowerTriangle l d k : Set (ℝ × ℝ)) ≃ₜ
      StandardDisk) := by
  let e := hingeHomeomorph (ne_of_gt hl) hh hk a d
  have himage : e '' (upperReference ∪ lowerReference) =
      upperTriangle l a h ∪ lowerTriangle l d k := hinge_union_image hl hh hk a d
  obtain ⟨r⟩ := reference_is_disk
  exact ⟨(Homeomorph.setCongr himage.symm).trans
    ((e.image (upperReference ∪ lowerReference)).symm.trans r)⟩

theorem reference_intersection :
    upperReference ∩ lowerReference =
      (fun t : ℝ => (t, (0 : ℝ))) '' Set.Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨⟨hx, hy, hs⟩, ⟨_, hy', _⟩⟩
    have hzero : p.2 = 0 := le_antisymm hy' hy
    exact ⟨p.1, ⟨hx, by linarith⟩, Prod.ext rfl hzero.symm⟩
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    exact ⟨⟨h₀, le_rfl, by simpa⟩, ⟨h₀, le_rfl, by simpa⟩⟩

theorem opposite_triangles_intersection {l h k : ℝ}
    (hl : 0 < l) (hh : 0 < h) (hk : 0 < k) (a d : ℝ) :
    upperTriangle l a h ∩ lowerTriangle l d k =
      segment ℝ (0, 0) (l, 0) := by
  have hi : Function.Injective (hinge l a d h k) :=
    (hingeHomeomorph (ne_of_gt hl) hh hk a d).injective
  rw [← hinge_upper_image hl hh hk a d, ← hinge_lower_image hl hh hk a d,
    ← Set.image_inter hi, reference_intersection, Set.image_image,
    segment_eq_image]
  congr 1
  funext t
  simp [hinge_seam, Prod.smul_mk, smul_eq_mul, mul_comm]

/-- Every rational row in the probe describes an instance of the preceding
theorem; the proof works uniformly for all real apex abscissae and heights. -/
theorem probe_family_is_disk {l : ℝ} (hl : 0 < l) (a d : ℝ) :
    Nonempty ((upperTriangle l a 1 ∪ lowerTriangle l d 1 : Set (ℝ × ℝ)) ≃ₜ
      StandardDisk) :=
  opposite_triangles_is_disk hl zero_lt_one zero_lt_one a d

theorem hinge_preserves_seam_parameter {l h k : ℝ}
    (hl : l ≠ 0) (hh : 0 < h) (hk : 0 < k) (a d t : ℝ) :
    (hingeHomeomorph hl hh hk a d).symm (l * t, 0) = (t, 0) := by
  change unhinge l a d h k (l * t, 0) = (t, 0)
  rw [← hinge_seam l a d h k t]
  exact unhinge_hinge hl hh hk a d (t, 0)

/-- The two normal directions remain separated everywhere, not just at the
three seam samples printed by the rational enumeration. -/
theorem hinge_cross_collision {l h k : ℝ}
    (hl : l ≠ 0) (hh : 0 < h) (hk : 0 < k) (a d : ℝ)
    {p q : ℝ × ℝ} (hp : 0 ≤ p.2) (hq : q.2 ≤ 0)
    (heq : hinge l a d h k p = hinge l a d h k q) :
    p = q ∧ p.2 = 0 ∧ q.2 = 0 := by
  have hpq : p = q := (hingeHomeomorph hl hh hk a d).injective heq
  have hzero : p.2 = 0 := le_antisymm (hpq ▸ hq) hp
  exact ⟨hpq, hzero, hpq ▸ hzero⟩

/-- A concrete nonconvex attachment is covered: both off-seam vertices lie
strictly to the left of the seam's first endpoint. -/
theorem reentrant_example_is_disk :
    Nonempty ((upperTriangle 1 (-2) 1 ∪ lowerTriangle 1 (-2) 1 :
      Set (ℝ × ℝ)) ≃ₜ StandardDisk) :=
  opposite_triangles_is_disk zero_lt_one zero_lt_one zero_lt_one (-2) (-2)

end SegmentAttachment

def qtopStringJoin : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "\n" ++ qtopStringJoin xs

section DiskAttachingCharts

def diskLeft : Set StandardDisk := {x | x.val.1 ≤ 0}
def diskRight : Set StandardDisk := {x | 0 ≤ x.val.1}
def diskSeam : Set StandardDisk := {x | x.val.1 = 0}

theorem diskLeft_closed : IsClosed diskLeft := by
  exact isClosed_le (continuous_fst.comp continuous_subtype_val) continuous_const

theorem diskRight_closed : IsClosed diskRight := by
  exact isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)

theorem disk_halves_cover : diskLeft ∪ diskRight = Set.univ := by
  ext x
  simp only [diskLeft, diskRight, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact le_total _ _

theorem disk_halves_intersection : diskLeft ∩ diskRight = diskSeam := by
  ext x
  change (x.val.1 ≤ 0 ∧ 0 ≤ x.val.1) ↔ x.val.1 = 0
  exact ⟨fun h => le_antisymm h.1 h.2, fun h => by simp [h]⟩

noncomputable def pasteDiskCharts
    (f g : StandardDisk → ℝ × ℝ) : StandardDisk → ℝ × ℝ := by
  classical
  exact diskLeft.piecewise f g

theorem pasteDiskCharts_left (f g : StandardDisk → ℝ × ℝ)
    {x : StandardDisk} (hx : x ∈ diskLeft) :
    pasteDiskCharts f g x = f x := by
  classical
  simp [pasteDiskCharts, hx]

theorem pasteDiskCharts_right (f g : StandardDisk → ℝ × ℝ)
    (hseam : EqOn f g diskSeam)
    {x : StandardDisk} (hx : x ∈ diskRight) :
    pasteDiskCharts f g x = g x := by
  classical
  by_cases hl : x ∈ diskLeft
  · rw [pasteDiskCharts_left f g hl]
    apply hseam
    rw [← disk_halves_intersection]
    exact ⟨hl, hx⟩
  · simp [pasteDiskCharts, hl]

theorem pasteDiskCharts_continuous
    (f g : StandardDisk → ℝ × ℝ)
    (hf : ContinuousOn f diskLeft) (hg : ContinuousOn g diskRight)
    (hseam : EqOn f g diskSeam) : Continuous (pasteDiskCharts f g) := by
  have hleft : ContinuousOn (pasteDiskCharts f g) diskLeft := by
    apply hf.congr
    intro x hx
    exact pasteDiskCharts_left f g hx
  have hright : ContinuousOn (pasteDiskCharts f g) diskRight := by
    apply hg.congr
    intro x hx
    exact pasteDiskCharts_right f g hseam hx
  have h := hleft.union_of_isClosed hright diskLeft_closed diskRight_closed
  rw [disk_halves_cover] at h
  exact continuousOn_univ.mp h

/-- Cross-chart collisions must be on the same parameter point of the seam. -/
theorem pasteDiskCharts_injective
    (f g : StandardDisk → ℝ × ℝ)
    (hf : InjOn f diskLeft) (hg : InjOn g diskRight)
    (hcross : ∀ x ∈ diskLeft, ∀ y ∈ diskRight, f x = g y → x = y) :
    Function.Injective (pasteDiskCharts f g) := by
  classical
  intro x y hxy
  by_cases hx : x ∈ diskLeft <;> by_cases hy : y ∈ diskLeft
  · exact hf hx hy (by simpa [pasteDiskCharts, hx, hy] using hxy)
  · have hyr : y ∈ diskRight := by
      change 0 ≤ y.val.1
      have hpos : 0 < y.val.1 := lt_of_not_ge hy
      exact hpos.le
    exact hcross x hx y hyr (by simpa [pasteDiskCharts, hx, hy] using hxy)
  · have hxr : x ∈ diskRight := by
      change 0 ≤ x.val.1
      have hpos : 0 < x.val.1 := lt_of_not_ge hx
      exact hpos.le
    exact (hcross y hy x hxr
      (by simpa [pasteDiskCharts, hx, hy] using hxy.symm)).symm
  · apply hg
    · have hpos : 0 < x.val.1 := lt_of_not_ge hx
      exact hpos.le
    · have hpos : 0 < y.val.1 := lt_of_not_ge hy
      exact hpos.le
    · simpa [pasteDiskCharts, hx, hy] using hxy

theorem pasteDiskCharts_range
    (f g : StandardDisk → ℝ × ℝ) (hseam : EqOn f g diskSeam) :
    Set.range (pasteDiskCharts f g) = f '' diskLeft ∪ g '' diskRight := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ diskLeft
    · exact Or.inl ⟨x, hx, (pasteDiskCharts_left f g hx).symm⟩
    · have hpos : 0 < x.val.1 := lt_of_not_ge hx
      have hr : x ∈ diskRight := hpos.le
      exact Or.inr ⟨x, hr, (pasteDiskCharts_right f g hseam hr).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, pasteDiskCharts_left f g hx⟩
    · exact ⟨x, pasteDiskCharts_right f g hseam hx⟩

/-- Actual chart data, with image equations identifying the two geometric pieces. -/
structure AttachingCharts (S T : Set (ℝ × ℝ)) where
  left : StandardDisk → ℝ × ℝ
  right : StandardDisk → ℝ × ℝ
  continuous_left : ContinuousOn left diskLeft
  continuous_right : ContinuousOn right diskRight
  injective_left : InjOn left diskLeft
  injective_right : InjOn right diskRight
  agree : EqOn left right diskSeam
  cross : ∀ x ∈ diskLeft, ∀ y ∈ diskRight, left x = right y → x = y
  image_left : left '' diskLeft = S
  image_right : right '' diskRight = T

noncomputable def AttachingCharts.map {S T : Set (ℝ × ℝ)}
    (c : AttachingCharts S T) : StandardDisk → (S ∪ T : Set (ℝ × ℝ)) :=
  fun x => ⟨pasteDiskCharts c.left c.right x, by
    have hx : pasteDiskCharts c.left c.right x ∈
        c.left '' diskLeft ∪ c.right '' diskRight := by
      rw [← pasteDiskCharts_range c.left c.right c.agree]
      exact ⟨x, rfl⟩
    rw [c.image_left, c.image_right] at hx
    exact hx⟩

theorem AttachingCharts.map_continuous {S T : Set (ℝ × ℝ)}
    (c : AttachingCharts S T) : Continuous c.map := by
  exact (pasteDiskCharts_continuous c.left c.right
    c.continuous_left c.continuous_right c.agree).subtype_mk _

theorem AttachingCharts.map_bijective {S T : Set (ℝ × ℝ)}
    (c : AttachingCharts S T) : Function.Bijective c.map := by
  constructor
  · intro x y h
    exact pasteDiskCharts_injective c.left c.right
      c.injective_left c.injective_right c.cross (congrArg Subtype.val h)
  · intro z
    have hz : z.val ∈ Set.range (pasteDiskCharts c.left c.right) := by
      rw [pasteDiskCharts_range _ _ c.agree, c.image_left, c.image_right]
      exact z.property
    obtain ⟨x, hx⟩ := hz
    exact ⟨x, Subtype.ext hx⟩

/-- The attaching map has a continuous inverse by compactness of the source disk. -/
noncomputable def AttachingCharts.homeomorph {S T : Set (ℝ × ℝ)}
    (c : AttachingCharts S T) : (S ∪ T : Set (ℝ × ℝ)) ≃ₜ StandardDisk :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective c.map c.map_bijective) c.map_continuous).symm

/-- This isolates the missing normalization of an arbitrary attaching arc. -/
theorem gluedDisksAreDisk_of_attachingCharts
    (hcharts : ∀ (S T : Set (ℝ × ℝ)),
      Nonempty (S ≃ₜ StandardDisk) → Nonempty (T ≃ₜ StandardDisk) →
      (∃ p q : ℝ × ℝ, p ≠ q ∧ S ∩ T = segment ℝ p q) →
      Nonempty (AttachingCharts S T)) : GluedDisksAreDisk := by
  intro S T hS hT hArc
  obtain ⟨c⟩ := hcharts S T hS hT hArc
  exact ⟨c.homeomorph⟩

end DiskAttachingCharts

section RectangleAttachment

def rectangle (a b l u : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc a b ×ˢ Set.Icc l u

theorem rectangle_compact (a b l u : ℝ) : IsCompact (rectangle a b l u) :=
  isCompact_Icc.prod isCompact_Icc

theorem rectangle_convex (a b l u : ℝ) : Convex ℝ (rectangle a b l u) :=
  (convex_Icc a b).prod (convex_Icc l u)

theorem rectangle_interior_nonempty {a b l u : ℝ}
    (hab : a < b) (hlu : l < u) : (interior (rectangle a b l u)).Nonempty := by
  let O : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo l u
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_Ioo
  have hsub : O ⊆ rectangle a b l u := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨⟨hx.1.le, hx.2.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
  have hm : ((a+b)/2, (l+u)/2) ∈ O := by
    constructor <;> constructor <;> dsimp <;> linarith
  exact ⟨_, (ho.subset_interior_iff.mpr hsub) hm⟩

theorem rectangle_disk {a b l u : ℝ} (hab : a < b) (hlu : l < u) :
    Nonempty (rectangle a b l u ≃ₜ StandardDisk) := by
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall
      (rectangle_convex a b l u) (rectangle_interior_nonempty hab hlu)
      (rectangle_compact a b l u).isBounded
  rw [(rectangle_compact a b l u).isClosed.closure_eq] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

theorem rectangle_attach_union {a b c l u : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    rectangle a b l u ∪ rectangle b c l u = rectangle a c l u := by
  ext p
  constructor
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact ⟨⟨hx.1, hx.2.trans hbc⟩, hy⟩
    · exact ⟨⟨hab.trans hx.1, hx.2⟩, hy⟩
  · rintro ⟨hx,hy⟩
    by_cases h : p.1 ≤ b
    · exact Or.inl ⟨⟨hx.1,h⟩,hy⟩
    · exact Or.inr ⟨⟨(lt_of_not_ge h).le,hx.2⟩,hy⟩

theorem rectangle_attach_inter {a b c l u : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    rectangle a b l u ∩ rectangle b c l u = {b} ×ˢ Set.Icc l u := by
  ext p
  constructor
  · rintro ⟨⟨hx,hy⟩,⟨hx',_⟩⟩
    exact ⟨le_antisymm hx.2 hx'.1,hy⟩
  · rintro ⟨hx,hy⟩
    have hx' : p.1 = b := hx
    exact ⟨⟨by simpa [hx'],hy⟩,⟨by simpa [hx'],hy⟩⟩

theorem rectangle_attach_is_disk {a b c l u : ℝ}
    (hab : a < b) (hbc : b < c) (hlu : l < u) :
    Nonempty ((rectangle a b l u ∪ rectangle b c l u : Set (ℝ × ℝ)) ≃ₜ
      StandardDisk) := by
  rw [rectangle_attach_union hab.le hbc.le]
  exact rectangle_disk (hab.trans hbc) hlu

end RectangleAttachment
section BoundaryChartCompatibility

theorem diskSeam_subset_left : diskSeam ⊆ diskLeft := by
  intro x hx
  change x.val.1 ≤ 0
  exact (show x.val.1 = 0 from hx).le

theorem diskSeam_subset_right : diskSeam ⊆ diskRight := by
  intro x hx
  change 0 ≤ x.val.1
  exact (show x.val.1 = 0 from hx).ge

theorem seam_image_subset_intersection
    {S T : Set (ℝ × ℝ)} (f g : StandardDisk → ℝ × ℝ)
    (heq : EqOn f g diskSeam)
    (hf : f '' diskLeft = S) (hg : g '' diskRight = T) :
    f '' diskSeam ⊆ S ∩ T := by
  rintro z ⟨x, hx, rfl⟩
  constructor
  · rw [← hf]
    exact ⟨x, diskSeam_subset_left hx, rfl⟩
  · rw [← hg]
    exact ⟨x, diskSeam_subset_right hx, (heq hx).symm⟩

/-- Once the common geometric segment is exactly the seam image, the
cross-chart collision condition follows from ordinary injectivity. -/
theorem cross_collision_of_seam_image
    {S T : Set (ℝ × ℝ)} (f g : StandardDisk → ℝ × ℝ)
    (hf : InjOn f diskLeft) (hg : InjOn g diskRight)
    (heq : EqOn f g diskSeam)
    (hS : f '' diskLeft = S) (hT : g '' diskRight = T)
    (hseam : f '' diskSeam = S ∩ T)
    (x : StandardDisk) (hx : x ∈ diskLeft)
    (y : StandardDisk) (hy : y ∈ diskRight) (hxy : f x = g y) : x = y := by
  have hz : f x ∈ S ∩ T := by
    constructor
    · rw [← hS]; exact ⟨x, hx, rfl⟩
    · rw [← hT]; exact ⟨y, hy, hxy.symm⟩
  rw [← hseam] at hz
  obtain ⟨w, hw, hwx⟩ := hz
  have hwx' : w = x := hf (diskSeam_subset_left hw) hx hwx
  have hwy : g w = g y := (heq hw).symm.trans (hwx.trans hxy)
  exact hwx'.symm.trans (hg (diskSeam_subset_right hw) hy hwy)

def attachingChartsOfSeamImage
    {S T : Set (ℝ × ℝ)} (f g : StandardDisk → ℝ × ℝ)
    (hfc : ContinuousOn f diskLeft) (hgc : ContinuousOn g diskRight)
    (hfi : InjOn f diskLeft) (hgi : InjOn g diskRight)
    (heq : EqOn f g diskSeam)
    (hS : f '' diskLeft = S) (hT : g '' diskRight = T)
    (hseam : f '' diskSeam = S ∩ T) : AttachingCharts S T where
  left := f
  right := g
  continuous_left := hfc
  continuous_right := hgc
  injective_left := hfi
  injective_right := hgi
  agree := heq
  cross := cross_collision_of_seam_image f g hfi hgi heq hS hT hseam
  image_left := hS
  image_right := hT

theorem disk_union_of_seam_image
    {S T : Set (ℝ × ℝ)} (f g : StandardDisk → ℝ × ℝ)
    (hfc : ContinuousOn f diskLeft) (hgc : ContinuousOn g diskRight)
    (hfi : InjOn f diskLeft) (hgi : InjOn g diskRight)
    (heq : EqOn f g diskSeam)
    (hS : f '' diskLeft = S) (hT : g '' diskRight = T)
    (hseam : f '' diskSeam = S ∩ T) :
    Nonempty ((S ∪ T : Set (ℝ × ℝ)) ≃ₜ StandardDisk) :=
  ⟨(attachingChartsOfSeamImage f g hfc hgc hfi hgi heq hS hT hseam).homeomorph⟩

/-- Conversely, the existing collision condition forces the overlap to be
the seam image. This identifies the exact geometric content it encodes. -/
theorem AttachingCharts.image_seam {S T : Set (ℝ × ℝ)}
    (c : AttachingCharts S T) : c.left '' diskSeam = S ∩ T := by
  apply Set.Subset.antisymm
  · exact seam_image_subset_intersection c.left c.right c.agree
      c.image_left c.image_right
  · rintro z ⟨hzS, hzT⟩
    rw [← c.image_left] at hzS
    rw [← c.image_right] at hzT
    obtain ⟨x, hx, hfx⟩ := hzS
    obtain ⟨y, hy, hgy⟩ := hzT
    have hxy : x = y := c.cross x hx y hy (hfx.trans hgy.symm)
    refine ⟨x, ?_, hfx⟩
    rw [← disk_halves_intersection]
    exact ⟨hx, hxy.symm ▸ hy⟩

/-!
The remaining `gluedDisksAreDisk_holds` needs boundary parametrization data:
from homeomorphisms of arbitrary S and T with the disk, identify the inverse
image of their shared segment as a boundary arc, and extend compatible arc
parametrizations to half-disk charts. The displayed triangle formulas supply
this normalization for straight-edged pieces. A finite enumeration of those
pieces does not supply the boundary-arc transport for arbitrary S and T.
No declaration in these sections uses `gluedDisksAreDisk_holds`.
-/

end BoundaryChartCompatibility

/-! ## Boundary-arc transport data

The abstract gluing argument needs the inverse images of the shared segment
under disk charts. This probe records the finite combinatorial data that a
polygonal chart would have to transport: cyclic boundary order, seam edge,
orientation, affine seam parameters, and the two complementary boundary
walks. It is deliberately rational and executable.
-/
section BoundaryArcData

abbrev QBoundaryPoint := ℚ × ℚ

structure QBoundaryWalk where
  vertices : List QBoundaryPoint
  seamStart : QBoundaryPoint
  seamEnd : QBoundaryPoint
  orientation : ℚ
  seamLengthSq : ℚ
  seamParameters : List ℚ
  deriving Repr, DecidableEq

structure QDiskGlueRow where
  left : QBoundaryWalk
  right : QBoundaryWalk
  seam : QBoundaryPoint × QBoundaryPoint
  endpointAgreement : Bool
  oppositeSide : Bool
  distinctBoundaryVertices : Bool
  deriving Repr

def qbdOrient (a b c : QBoundaryPoint) : ℚ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def qbdLengthSq (a b : QBoundaryPoint) : ℚ :=
  (b.1-a.1)^2 + (b.2-a.2)^2

def qbdParam (a b p : QBoundaryPoint) : ℚ :=
  if b.1 ≠ a.1 then (p.1-a.1)/(b.1-a.1)
  else (p.2-a.2)/(b.2-a.2)

def qbdSeamParameters (a b : QBoundaryPoint) : List ℚ :=
  [qbdParam a b a, qbdParam a b ((a.1+b.1)/2, (a.2+b.2)/2), qbdParam a b b]

def qbdDistinct (vs : List QBoundaryPoint) : Bool :=
  decide (vs.toFinset.card = vs.length)

def qbdLeftWalk (length apex : ℚ) : QBoundaryWalk :=
  let a := (apex, 1)
  let b := (0, 0)
  let c := (length, 0)
  { vertices := [a,b,c]
    seamStart := b
    seamEnd := c
    orientation := qbdOrient a b c
    seamLengthSq := qbdLengthSq b c
    seamParameters := qbdSeamParameters b c }

def qbdRightWalk (length apex : ℚ) : QBoundaryWalk :=
  let a := (0, 0)
  let b := (apex, -1)
  let c := (length, 0)
  { vertices := [a,b,c]
    seamStart := a
    seamEnd := c
    orientation := qbdOrient a b c
    seamLengthSq := qbdLengthSq a c
    seamParameters := qbdSeamParameters a c }

def qbdGlue (length leftApex rightApex : ℚ) : QDiskGlueRow :=
  let l := qbdLeftWalk length leftApex
  let r := qbdRightWalk length rightApex
  { left := l
    right := r
    seam := ((0,0), (length,0))
    endpointAgreement := decide (l.seamStart = r.seamStart ∧ l.seamEnd = r.seamEnd)
    oppositeSide := decide (l.orientation > 0 ∧ r.orientation > 0)
    /- The seam endpoints are intentionally shared by both boundary walks;
       distinctness is checked within each walk, where it is the relevant
       polygonal regularity condition. -/
    distinctBoundaryVertices := qbdDistinct l.vertices && qbdDistinct r.vertices }

def qbdValid (z : QDiskGlueRow) : Bool :=
  z.endpointAgreement && z.oppositeSide && z.distinctBoundaryVertices

def qbdLengthPool : List ℚ := [1, 2, 3, 5]
def qbdApexPool : List ℚ := [-3, -2, -1, 0, 1, 2, 3]

def qbdPool : List QDiskGlueRow := do
  let l ← qbdLengthPool
  let a ← qbdApexPool
  let d ← qbdApexPool
  pure (qbdGlue l a d)

def qbdFailures : List QDiskGlueRow := qbdPool.filter (fun z => !qbdValid z)
def qbdSuccesses : List QDiskGlueRow := qbdPool.filter qbdValid

def qbdParameterPool : List (ℚ × ℚ × ℚ) :=
  qbdPool.map fun z =>
    (z.left.seamParameters.getD 0 0,
      z.left.seamParameters.getD 1 0,
      z.left.seamParameters.getD 2 0)

def qbdParameterFailures : List (ℚ × ℚ × ℚ) :=
  qbdParameterPool.filter (fun p => p ≠ (0, 1/2, 1))





end BoundaryArcData

/-! ## Arbitrary disk boundary arc request

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

The rational tables above only see polygonal instances. This record names
the exact input that is absent for arbitrary disk subsets: chosen disk charts,
the preimages of the common segment, endpoint preserving arc parametrizations,
and half disk extensions. Its fields are propositions rather than defaults;
constructing a value is therefore a real witness-observation task.
-/
section ArbitraryBoundaryArc

abbrev UnitInterval := Set.Icc (0 : ℝ) 1

def standardBoundary : Set StandardDisk :=
  {x | ‖(x.val : ℝ × ℝ)‖ = 1}

structure BoundaryArcRequest where
  S : Set (ℝ × ℝ)
  T : Set (ℝ × ℝ)
  p : ℝ × ℝ
  q : ℝ × ℝ
  p_ne_q : p ≠ q
  leftDisk : Nonempty (S ≃ₜ StandardDisk)
  rightDisk : Nonempty (T ≃ₜ StandardDisk)
  sharedSegment : S ∩ T = segment ℝ p q

structure BoundaryArcWitness (r : BoundaryArcRequest) where
  leftChart : r.S ≃ₜ StandardDisk
  rightChart : r.T ≃ₜ StandardDisk
  leftArc : Set StandardDisk
  rightArc : Set StandardDisk
  leftArc_preimage : ∀ x : r.S,
    x.val ∈ segment ℝ r.p r.q ↔ leftChart x ∈ leftArc
  rightArc_preimage : ∀ x : r.T,
    x.val ∈ segment ℝ r.p r.q ↔ rightChart x ∈ rightArc
  leftParam : UnitInterval → StandardDisk
  rightParam : UnitInterval → StandardDisk
  leftParam_continuous : Continuous leftParam
  rightParam_continuous : Continuous rightParam
  leftParam_injective : Function.Injective leftParam
  rightParam_injective : Function.Injective rightParam
  leftParam_image : Set.range leftParam = leftArc
  rightParam_image : Set.range rightParam = rightArc
  left_endpoint : leftParam ⟨0, by norm_num⟩ = leftChart ⟨r.p, by
    have hp : r.p ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact left_mem_segment ℝ r.p r.q
    exact hp.1⟩
  left_endpoint_one : leftParam ⟨1, by norm_num⟩ = leftChart ⟨r.q, by
    have hq : r.q ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact right_mem_segment ℝ r.p r.q
    exact hq.1⟩
  right_endpoint : rightParam ⟨0, by norm_num⟩ = rightChart ⟨r.p, by
    have hp : r.p ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact left_mem_segment ℝ r.p r.q
    exact hp.2⟩
  right_endpoint_one : rightParam ⟨1, by norm_num⟩ = rightChart ⟨r.q, by
    have hq : r.q ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact right_mem_segment ℝ r.p r.q
    exact hq.2⟩
  left_arc_in_boundary : leftArc ⊆ standardBoundary
  right_arc_in_boundary : rightArc ⊆ standardBoundary
  left_half_extension :
    ∃ f : StandardDisk → ℝ × ℝ, ContinuousOn f diskLeft ∧
      InjOn f diskLeft ∧ f '' diskLeft = r.S
  right_half_extension :
    ∃ g : StandardDisk → ℝ × ℝ, ContinuousOn g diskRight ∧
      InjOn g diskRight ∧ g '' diskRight = r.T

def boundaryArcMissingFields : List String :=
  ["leftArc_preimage", "rightArc_preimage", "leftParam",
   "rightParam", "leftParam_image", "rightParam_image",
   "left_half_extension", "right_half_extension"]

def boundaryArcWitnessSummary {r : BoundaryArcRequest}
    (_w : BoundaryArcWitness r) : String :=
  "boundary arc images observed; endpoint and boundary containment fields supplied"

structure ComputableArcRow where
  name : String
  vertices : List QBoundaryPoint
  seamStartIndex : Nat
  seamEndIndex : Nat
  seamParameters : List ℚ
  endpointOrder : Bool
  simpleBoundary : Bool
  boundaryArcImageKnown : Bool
  halfDiskExtensionKnown : Bool
  deriving Repr

def qbdTriangleRow (name : String) (length leftApex rightApex : ℚ) : ComputableArcRow :=
  { name := name
    vertices := [(leftApex, 1), (0, 0), (length, 0), (rightApex, -1)]
    seamStartIndex := 1
    seamEndIndex := 2
    seamParameters := [0, 1/2, 1]
    endpointOrder := decide (0 < length)
    simpleBoundary := decide (leftApex ≠ rightApex)
    boundaryArcImageKnown := true
    halfDiskExtensionKnown := true }

def arbitraryArcProbePool : List ComputableArcRow :=
  [qbdTriangleRow "unit" 1 (-2) 2,
   qbdTriangleRow "wide" 5 (-3) 3,
   qbdTriangleRow "left-reentrant" 2 (-3) 1,
   qbdTriangleRow "right-reentrant" 3 (-1) 3]

def arbitraryArcProbeFailures : List ComputableArcRow :=
  arbitraryArcProbePool.filter (fun r =>
    !r.endpointOrder || !r.simpleBoundary ||
      !r.boundaryArcImageKnown || !r.halfDiskExtensionKnown)


theorem boundaryArcWitness_has_disk_charts {r : BoundaryArcRequest}
    (w : BoundaryArcWitness r) :
    Nonempty (r.S ≃ₜ StandardDisk) ∧ Nonempty (r.T ≃ₜ StandardDisk) :=
  ⟨⟨w.leftChart⟩, ⟨w.rightChart⟩⟩


end ArbitraryBoundaryArc

/-! ## Generated data for an arbitrary request

The chart choices and the two seam preimages can be generated immediately
from a `BoundaryArcRequest`. The remaining fields are deliberately retained
as hypotheses: a homeomorphism to the disk alone does not provide an
executable parametrization of an arbitrary embedded arc.
-/
section GeneratedBoundaryArc

noncomputable def generatedLeftChart (r : BoundaryArcRequest) : r.S ≃ₜ StandardDisk :=
  Classical.choice r.leftDisk

noncomputable def generatedRightChart (r : BoundaryArcRequest) : r.T ≃ₜ StandardDisk :=
  Classical.choice r.rightDisk

def leftSegmentPreimage (r : BoundaryArcRequest) : Set r.S :=
  {x | x.val ∈ segment ℝ r.p r.q}

def rightSegmentPreimage (r : BoundaryArcRequest) : Set r.T :=
  {x | x.val ∈ segment ℝ r.p r.q}

noncomputable def generatedLeftArc (r : BoundaryArcRequest) : Set StandardDisk :=
  generatedLeftChart r '' leftSegmentPreimage r

noncomputable def generatedRightArc (r : BoundaryArcRequest) : Set StandardDisk :=
  generatedRightChart r '' rightSegmentPreimage r

theorem generatedLeftArc_mem_iff (r : BoundaryArcRequest) (x : r.S) :
    generatedLeftChart r x ∈ generatedLeftArc r ↔
      x.val ∈ segment ℝ r.p r.q := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    change y.val ∈ segment ℝ r.p r.q at hy
    have : y = x := (generatedLeftChart r).injective hxy
    simpa [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem generatedRightArc_mem_iff (r : BoundaryArcRequest) (x : r.T) :
    generatedRightChart r x ∈ generatedRightArc r ↔
      x.val ∈ segment ℝ r.p r.q := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    change y.val ∈ segment ℝ r.p r.q at hy
    have : y = x := (generatedRightChart r).injective hxy
    simpa [this] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

structure GeneratedBoundaryArcData (r : BoundaryArcRequest) where
  leftChart : r.S ≃ₜ StandardDisk
  rightChart : r.T ≃ₜ StandardDisk
  leftArc : Set StandardDisk
  rightArc : Set StandardDisk
  leftArc_generated : leftArc = leftChart '' leftSegmentPreimage r
  rightArc_generated : rightArc = rightChart '' rightSegmentPreimage r
  leftEndpoint : leftChart ⟨r.p, by
    have hp : r.p ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact left_mem_segment ℝ r.p r.q
    exact hp.1⟩ ∈ leftArc
  rightEndpoint : rightChart ⟨r.p, by
    have hp : r.p ∈ r.S ∩ r.T := by
      rw [r.sharedSegment]
      exact left_mem_segment ℝ r.p r.q
    exact hp.2⟩ ∈ rightArc

noncomputable def generateBoundaryArcData
    (r : BoundaryArcRequest) : GeneratedBoundaryArcData r where
  leftChart := generatedLeftChart r
  rightChart := generatedRightChart r
  leftArc := generatedLeftArc r
  rightArc := generatedRightArc r
  leftArc_generated := rfl
  rightArc_generated := rfl
  leftEndpoint := by
    refine ⟨_, ?_, rfl⟩
    change r.p ∈ segment ℝ r.p r.q
    exact left_mem_segment ℝ r.p r.q
  rightEndpoint := by
    refine ⟨_, ?_, rfl⟩
    change r.p ∈ segment ℝ r.p r.q
    exact left_mem_segment ℝ r.p r.q

theorem generatedBoundaryArcData_exists (r : BoundaryArcRequest) :
    Nonempty (GeneratedBoundaryArcData r) :=
  ⟨generateBoundaryArcData r⟩

end GeneratedBoundaryArc

/-! ## Parameter-edge execution

These rows exercise the degeneracies that a generated witness must reject or
handle explicitly: zero and negative seam length, coincident apex parameters,
and apexes at the seam's endpoint abscissae.
-/
section BoundaryArcParameterEdges

def boundaryArcParameterEdges : List ComputableArcRow :=
  [qbdTriangleRow "zero-length" 0 0 0,
   qbdTriangleRow "negative-length" (-1) (-2) 2,
   qbdTriangleRow "coincident-apices" 1 2 2,
   qbdTriangleRow "left-endpoint-apex" 1 0 2,
   qbdTriangleRow "right-endpoint-apex" 1 2 0,
   qbdTriangleRow "both-endpoint-apices" 1 0 0,
   qbdTriangleRow "large-negative-apex" 3 (-100) 100,
   qbdTriangleRow "symmetric-zero-apex" 2 0 0]

def boundaryArcParameterEdgeFailures : List ComputableArcRow :=
  boundaryArcParameterEdges.filter (fun r =>
    !r.endpointOrder || !r.simpleBoundary ||
      !r.boundaryArcImageKnown || !r.halfDiskExtensionKnown)



end BoundaryArcParameterEdges

/-! ## Raw polygonal boundary-arc witness pool

The earlier edge table only recorded booleans. This pool carries the actual
candidate boundary walks and extension triangulations. A row is useful for
identifying a closed form because the seam endpoints, cyclic order, sample
parameters, and every fan face are printed rather than compressed into a
status bit.
-/
section RawBoundaryArcWitnessPool

structure QArcWitnessRow where
  name : String
  leftBoundary : List QBoundaryPoint
  rightBoundary : List QBoundaryPoint
  seam : QBoundaryPoint × QBoundaryPoint
  leftArc : List QBoundaryPoint
  rightArc : List QBoundaryPoint
  leftArcParameters : List ℚ
  rightArcParameters : List ℚ
  leftFanFaces : List (QBoundaryPoint × QBoundaryPoint × QBoundaryPoint)
  rightFanFaces : List (QBoundaryPoint × QBoundaryPoint × QBoundaryPoint)
  endpointOrder : Bool
  boundaryVerticesDistinct : Bool
  arcParameterizationExplicit : Bool
  halfDiskExtensionExplicit : Bool
  deriving Repr

def qarcUnitParameters : List ℚ := [0, 1/4, 1/2, 3/4, 1]

def qarcRow (name : String) (left right : List QBoundaryPoint)
    (s t : QBoundaryPoint) (la ra : List QBoundaryPoint)
    (lf rf : List (QBoundaryPoint × QBoundaryPoint × QBoundaryPoint)) :
    QArcWitnessRow :=
  { name := name
    leftBoundary := left
    rightBoundary := right
    seam := (s,t)
    leftArc := la
    rightArc := ra
    leftArcParameters := qarcUnitParameters
    rightArcParameters := qarcUnitParameters
    leftFanFaces := lf
    rightFanFaces := rf
    endpointOrder := decide (s ≠ t)
    boundaryVerticesDistinct := decide
      (left.toFinset.card = left.length ∧ right.toFinset.card = right.length)
    arcParameterizationExplicit := decide (la.length = qarcUnitParameters.length)
    halfDiskExtensionExplicit := decide (lf ≠ [] ∧ rf ≠ []) }

def qarcRectangleRows : List QArcWitnessRow :=
  [qarcRow "rectangle-bottom" [(0,0),(1,0),(1,1),(0,1)]
      [(0,0),(1,0),(1,-1),(0,-1)] (0,0) (1,0)
      [(0,0),(1/4,0),(1/2,0),(3/4,0),(1,0)]
      [(0,0),(1/4,0),(1/2,0),(3/4,0),(1,0)]
      [((0,0),(1,0),(1,1)),((0,0),(1,1),(0,1))]
      [((0,0),(1,0),(1,-1)),((0,0),(1,-1),(0,-1))],
   qarcRow "rectangle-right" [(0,0),(1,0),(1,1),(0,1)]
      [(1,0),(2,0),(2,-1),(1,-1)] (1,0) (1,1)
      [(1,0),(1,1/4),(1,1/2),(1,3/4),(1,1)]
      [(1,0),(1,1/4),(1,1/2),(1,3/4),(1,1)]
      [((1,0),(1,1),(0,1)),((1,0),(0,1),(0,0))]
      [((1,0),(1,1),(2,-1)),((1,0),(2,-1),(2,0))]]

def qarcPolygonRows : List QArcWitnessRow :=
  [qarcRow "pentagon-diagonal" [(0,0),(2,0),(3,1),(1,2),(-1,1)]
      [(0,0),(2,0),(3,-1),(1,-2),(-1,-1)] (0,0) (2,0)
      [(0,0),(1/4,0),(1/2,0),(3/4,0),(2,0)]
      [(0,0),(1/4,0),(1/2,0),(3/4,0),(2,0)]
      [((0,0),(2,0),(3,1)),((0,0),(3,1),(1,2)),((0,0),(1,2),(-1,1))]
      [((0,0),(2,0),(3,-1)),((0,0),(3,-1),(1,-2)),((0,0),(1,-2),(-1,-1))],
   qarcRow "hexagon-middle" [(-2,0),(-1,1),(1,1),(2,0),(1,-1),(-1,-1)]
      [(-2,0),(-1,-1),(1,-1),(2,0),(1,1),(-1,1)] (-2,0) (2,0)
      [(-2,0),(-1,0),(0,0),(1,0),(2,0)]
      [(-2,0),(-1,0),(0,0),(1,0),(2,0)]
      [((-2,0),(-1,1),(1,1)),((-2,0),(1,1),(2,0)),
       ((-2,0),(2,0),(1,-1)),((-2,0),(1,-1),(-1,-1))]
      [((-2,0),(-1,-1),(1,-1)),((-2,0),(1,-1),(2,0)),
       ((-2,0),(2,0),(1,1)),((-2,0),(1,1),(-1,1))],
   qarcRow "reentrant-left" [(0,0),(3,0),(2,1),(3,2),(0,2),(-1,1)]
      [(0,0),(3,0),(3,-2),(1,-1),(3,-4),(0,-4)] (0,0) (3,0)
      [(0,0),(3/4,0),(3/2,0),(9/4,0),(3,0)]
      [(0,0),(3/4,0),(3/2,0),(9/4,0),(3,0)]
      [((0,0),(3,0),(2,1)),((0,0),(2,1),(3,2)),
       ((0,0),(3,2),(0,2)),((0,0),(0,2),(-1,1))]
      [((0,0),(3,0),(3,-2)),((0,0),(3,-2),(1,-1)),
       ((0,0),(1,-1),(3,-4)),((0,0),(3,-4),(0,-4))]]

def qarcWitnessPool : List QArcWitnessRow := qarcRectangleRows ++ qarcPolygonRows

def qarcWitnessFailures : List QArcWitnessRow :=
  qarcWitnessPool.filter (fun r =>
    !r.endpointOrder || !r.boundaryVerticesDistinct ||
      !r.arcParameterizationExplicit || !r.halfDiskExtensionExplicit)




end RawBoundaryArcWitnessPool

/-! ## Explicit affine map payloads

Each fan face above is now turned into an actual affine map on the reference
triangle. The source triangle is the standard rational triangle, while the
target triangle is a listed face of the polygonal disk. Values at the three
vertices, the barycenter, and edge midpoints are serialized, so later checks
can inspect the maps themselves rather than a boolean claim that an extension
exists.
-/
section ExplicitAffineMapPayload

def qmapReferenceTriangle : List QBoundaryPoint := [(0,0),(1,0),(0,1)]

def qmapAffine (target : QBoundaryPoint × QBoundaryPoint × QBoundaryPoint)
    (u : QBoundaryPoint) : QBoundaryPoint :=
  ((1-u.1-u.2)*target.1.1 + u.1*target.2.1.1 + u.2*target.2.2.1,
   (1-u.1-u.2)*target.1.2 + u.1*target.2.1.2 + u.2*target.2.2.2)

structure QAffineMapPayload where
  sourceTriangle : List QBoundaryPoint
  targetTriangle : QBoundaryPoint × QBoundaryPoint × QBoundaryPoint
  sourceSamples : List QBoundaryPoint
  targetSamples : List QBoundaryPoint
  deriving Repr

def qmapSamples : List QBoundaryPoint :=
  [(0,0),(1,0),(0,1),(1/2,0),(0,1/2),(1/2,1/2),(1/3,1/3)]

def qmapPayload (target : QBoundaryPoint × QBoundaryPoint × QBoundaryPoint) :
    QAffineMapPayload :=
  { sourceTriangle := qmapReferenceTriangle
    targetTriangle := target
    sourceSamples := qmapSamples
    targetSamples := qmapSamples.map (qmapAffine target) }

def qarcLeftMapPayloads (r : QArcWitnessRow) : List QAffineMapPayload :=
  r.leftFanFaces.map qmapPayload

def qarcRightMapPayloads (r : QArcWitnessRow) : List QAffineMapPayload :=
  r.rightFanFaces.map qmapPayload

structure QAffineMapInspection where
  targetTriangle : QBoundaryPoint × QBoundaryPoint × QBoundaryPoint
  deriving Repr

def qmapInspection (p : QAffineMapPayload) : QAffineMapInspection :=
  { targetTriangle := p.targetTriangle }

def qarcMapPayloadFailures : List String :=
  qarcWitnessPool.filterMap fun r =>
    if (qarcLeftMapPayloads r).isEmpty || (qarcRightMapPayloads r).isEmpty then
      some r.name
    else none




/-! Exact affine verification. Nonempty lists of faces do not establish
a glued chart: determinants, shared-edge transitions, and parameter values
must agree. Keep the original candidate rows, including counterexamples. -/
namespace AffinePayloadVerification

abbrev Triangle := QBoundaryPoint × QBoundaryPoint × QBoundaryPoint

def determinant (t : Triangle) : ℚ := qbdOrient t.1 t.2.1 t.2.2

def inverse (t : Triangle) (p : QBoundaryPoint) : QBoundaryPoint :=
  (qbdOrient t.1 p t.2.2 / determinant t,
   qbdOrient t.1 t.2.1 p / determinant t)

theorem inverse_affine (t : Triangle) (hdet : determinant t ≠ 0)
    (p : QBoundaryPoint) : inverse t (qmapAffine t p) = p := by
  apply Prod.ext <;>
    simp only [inverse, qmapAffine] <;>
    field_simp [hdet] <;>
    (dsimp only [determinant, qbdOrient]; ring)

theorem affine_inverse (t : Triangle) (hdet : determinant t ≠ 0)
    (p : QBoundaryPoint) : qmapAffine t (inverse t p) = p := by
  apply Prod.ext <;>
    simp only [inverse, qmapAffine] <;>
    field_simp [hdet] <;>
    (dsimp only [determinant, qbdOrient]; ring)

theorem affine_injective (t : Triangle) (hdet : determinant t ≠ 0) :
    Function.Injective (qmapAffine t) := by
  intro p q hpq
  have h := congrArg (inverse t) hpq
  simpa only [inverse_affine t hdet] using h

theorem vertex_first (t : Triangle) : qmapAffine t (0, 0) = t.1 := by
  simp [qmapAffine]

theorem vertex_second (t : Triangle) : qmapAffine t (1, 0) = t.2.1 := by
  simp [qmapAffine]

theorem vertex_third (t : Triangle) : qmapAffine t (0, 1) = t.2.2 := by
  simp [qmapAffine]

/-- Adjacent fan pieces agree on the whole common parameter edge. Their
local source coordinates are different and are explicitly related here. -/
theorem shared_edge (t u : Triangle) (hbase : t.1 = u.1)
    (hedge : t.2.2 = u.2.1) (s : ℚ) :
    qmapAffine t (0, s) = qmapAffine u (s, 0) := by
  apply Prod.ext <;> simp [qmapAffine, hbase, hedge]

def interpolate (p q : QBoundaryPoint) (s : ℚ) : QBoundaryPoint :=
  ((1-s)*p.1+s*q.1, (1-s)*p.2+s*q.2)

def transitions (ts : List Triangle) : List (Triangle × Triangle) :=
  ts.zip ts.tail

def brokenTransitions (ts : List Triangle) : List (Triangle × Triangle) :=
  (transitions ts).filter fun pair =>
    decide (pair.1.1 ≠ pair.2.1 ∨ pair.1.2.2 ≠ pair.2.2.1)

def degenerateFaces (ts : List Triangle) : List Triangle :=
  ts.filter fun t => determinant t == 0

def facesOutsideVertexList (vs : List QBoundaryPoint) (ts : List Triangle) :
    List Triangle :=
  ts.filter fun t => !(vs.contains t.1 && vs.contains t.2.1 && vs.contains t.2.2)

structure ParameterMismatch where
  index : ℕ
  parameter : ℚ
  supplied : QBoundaryPoint
  expected : QBoundaryPoint
  deriving Repr

def parameterMismatches (p q : QBoundaryPoint) (parameters : List ℚ)
    (samples : List QBoundaryPoint) : List ParameterMismatch :=
  ((parameters.zip samples).zipIdx).filterMap fun row =>
    let expected := interpolate p q row.1.1
    if row.1.2 == expected then none
    else some ⟨row.2, row.1.1, row.1.2, expected⟩

structure Audit where
  name : String
  seamNondegenerate : Bool
  leftParameterCount : ℕ
  rightParameterCount : ℕ
  leftSampleCount : ℕ
  rightSampleCount : ℕ
  leftMismatches : List ParameterMismatch
  rightMismatches : List ParameterMismatch
  leftDeterminants : List ℚ
  rightDeterminants : List ℚ
  leftDegenerate : List Triangle
  rightDegenerate : List Triangle
  leftBrokenTransitions : List (Triangle × Triangle)
  rightBrokenTransitions : List (Triangle × Triangle)
  leftUnknownVertices : List Triangle
  rightUnknownVertices : List Triangle
  deriving Repr

def audit (r : QArcWitnessRow) : Audit :=
  { name := r.name
    seamNondegenerate := decide (r.seam.1 ≠ r.seam.2)
    leftParameterCount := r.leftArcParameters.length
    rightParameterCount := r.rightArcParameters.length
    leftSampleCount := r.leftArc.length
    rightSampleCount := r.rightArc.length
    leftMismatches := parameterMismatches r.seam.1 r.seam.2 r.leftArcParameters r.leftArc
    rightMismatches := parameterMismatches r.seam.1 r.seam.2 r.rightArcParameters r.rightArc
    leftDeterminants := r.leftFanFaces.map determinant
    rightDeterminants := r.rightFanFaces.map determinant
    leftDegenerate := degenerateFaces r.leftFanFaces
    rightDegenerate := degenerateFaces r.rightFanFaces
    leftBrokenTransitions := brokenTransitions r.leftFanFaces
    rightBrokenTransitions := brokenTransitions r.rightFanFaces
    leftUnknownVertices := facesOutsideVertexList r.leftBoundary r.leftFanFaces
    rightUnknownVertices := facesOutsideVertexList r.rightBoundary r.rightFanFaces }

/-- Exact point/parameter disagreements are retained, not collapsed to a
success flag. Different parameter/sample lengths are retained separately. -/
def audits : List Audit := qarcWitnessPool.map audit

def inverseSamples (t : Triangle) : List (QBoundaryPoint × QBoundaryPoint × QBoundaryPoint) :=
  qmapSamples.map fun p => (p, qmapAffine t p, inverse t (qmapAffine t p))

def inversePayloads : List (String × List (Triangle × List
    (QBoundaryPoint × QBoundaryPoint × QBoundaryPoint))) :=
  qarcWitnessPool.map fun r =>
    (r.name, (r.leftFanFaces ++ r.rightFanFaces).map fun t => (t, inverseSamples t))

/- These are algebraic and local gluing checks. They do not assert global
coverage, simplicity, or injectivity of a pasted polygonal chart. In
particular, identical hexagonal regions on both sides remain visible. -/

end AffinePayloadVerification

end ExplicitAffineMapPayload

namespace SegmentParametrization

/-! The interval parametrization is obtained by composing the straight
segment with a supplied chart. This construction works for every request;
neither boundary containment nor an extension theorem is needed here. -/

noncomputable def point (p q : ℝ × ℝ) (t : UnitInterval) : ℝ × ℝ :=
  AffineMap.lineMap p q (t : ℝ)

theorem point_mem (p q : ℝ × ℝ) (t : UnitInterval) :
    point p q t ∈ segment ℝ p q :=
  lineMap_mem_segment ℝ p q t.property

theorem point_continuous (p q : ℝ × ℝ) : Continuous (point p q) := by
  unfold point
  fun_prop

theorem point_injective {p q : ℝ × ℝ} (hpq : p ≠ q) :
    Function.Injective (point p q) := by
  intro s t h
  exact Subtype.ext (AffineMap.lineMap_injective (k := ℝ) hpq h)

theorem point_range (p q : ℝ × ℝ) :
    Set.range (point p q) = segment ℝ p q := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact point_mem p q t
  · intro hx
    rw [segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, htx⟩ := hx
    exact ⟨⟨t, ht⟩, htx⟩

theorem point_zero (p q : ℝ × ℝ) :
    point p q ⟨0, by norm_num⟩ = p := by simp [point]

theorem point_one (p q : ℝ × ℝ) :
    point p q ⟨1, by norm_num⟩ = q := by simp [point]

noncomputable def intoSet {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : segment ℝ p q ⊆ S) (t : UnitInterval) : S :=
  ⟨point p q t, hS (point_mem p q t)⟩

theorem intoSet_continuous {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (hS : segment ℝ p q ⊆ S) : Continuous (intoSet hS) :=
  (point_continuous p q).subtype_mk _

noncomputable def chartParam {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) :
    UnitInterval → StandardDisk := fun t => e (intoSet hS t)

def chartArc {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : Set StandardDisk :=
  e '' {x : S | x.val ∈ segment ℝ p q}

theorem chartParam_continuous {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) :
    Continuous (chartParam e hS) :=
  e.continuous.comp (intoSet_continuous hS)

theorem chartParam_injective {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q) :
    Function.Injective (chartParam e hS) := by
  intro s t h
  exact point_injective hpq (congrArg Subtype.val (e.injective h))

theorem chartParam_range {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) :
    Set.range (chartParam e hS) = chartArc (p := p) (q := q) e := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨intoSet hS t, point_mem p q t, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := (point_range p q).symm ▸ hx
    exact ⟨t, congrArg e (Subtype.ext ht)⟩

theorem chartParam_zero {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) :
    chartParam e hS ⟨0, by norm_num⟩ = e ⟨p, hS (left_mem_segment ℝ p q)⟩ := by
  apply congrArg e
  apply Subtype.ext
  exact point_zero p q

theorem chartParam_one {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) :
    chartParam e hS ⟨1, by norm_num⟩ = e ⟨q, hS (right_mem_segment ℝ p q)⟩ := by
  apply congrArg e
  apply Subtype.ext
  exact point_one p q

theorem segment_subset_left (r : BoundaryArcRequest) : segment ℝ r.p r.q ⊆ r.S := by
  intro x hx
  have h : x ∈ r.S ∩ r.T := r.sharedSegment.symm ▸ hx
  exact h.1

theorem segment_subset_right (r : BoundaryArcRequest) : segment ℝ r.p r.q ⊆ r.T := by
  intro x hx
  have h : x ∈ r.S ∩ r.T := r.sharedSegment.symm ▸ hx
  exact h.2

noncomputable def leftParam (r : BoundaryArcRequest) : UnitInterval → StandardDisk :=
  chartParam (generatedLeftChart r) (segment_subset_left r)

noncomputable def rightParam (r : BoundaryArcRequest) : UnitInterval → StandardDisk :=
  chartParam (generatedRightChart r) (segment_subset_right r)

theorem leftParam_continuous (r : BoundaryArcRequest) : Continuous (leftParam r) :=
  chartParam_continuous _ _

theorem rightParam_continuous (r : BoundaryArcRequest) : Continuous (rightParam r) :=
  chartParam_continuous _ _

theorem leftParam_injective (r : BoundaryArcRequest) : Function.Injective (leftParam r) :=
  chartParam_injective _ _ r.p_ne_q

theorem rightParam_injective (r : BoundaryArcRequest) : Function.Injective (rightParam r) :=
  chartParam_injective _ _ r.p_ne_q

theorem leftParam_range (r : BoundaryArcRequest) :
    Set.range (leftParam r) = generatedLeftArc r := chartParam_range _ _

theorem rightParam_range (r : BoundaryArcRequest) :
    Set.range (rightParam r) = generatedRightArc r := chartParam_range _ _

end SegmentParametrization

namespace HalfDiskCoordinates

/-! `StandardDisk` uses the product norm. Its underlying set is the square
[-1,1]², so an unrestricted half-disk chart has an elementary affine formula.
These charts cover the disk; seam alignment is a separate requirement. -/

theorem disk_bounds (p : ℝ × ℝ) : p ∈ StandardDisk ↔
    (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp [StandardDisk, Metric.mem_closedBall, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_le]

noncomputable def expandLeft (x : StandardDisk) : StandardDisk :=
  ⟨(2 * min x.val.1 0 + 1, x.val.2), by
    have hx := (disk_bounds x.val).mp x.property
    have hlo : (-1 : ℝ) ≤ min x.val.1 0 := le_min hx.1.1 (by norm_num)
    have hhi : min x.val.1 0 ≤ 0 := min_le_right _ _
    apply (disk_bounds _).mpr
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, hx.2⟩⟩

noncomputable def compressLeft (x : StandardDisk) : StandardDisk :=
  ⟨((x.val.1 - 1) / 2, x.val.2), by
    have hx := (disk_bounds x.val).mp x.property
    apply (disk_bounds _).mpr
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, hx.2⟩⟩

theorem compressLeft_mem (x : StandardDisk) : compressLeft x ∈ diskLeft := by
  have hx := (disk_bounds x.val).mp x.property
  change (x.val.1 - 1) / 2 ≤ 0
  linarith

theorem expandLeft_compressLeft (x : StandardDisk) : expandLeft (compressLeft x) = x := by
  have hx : (x.val.1 - 1) / 2 ≤ 0 := compressLeft_mem x
  apply Subtype.ext
  apply Prod.ext
  · change 2 * min ((x.val.1 - 1) / 2) 0 + 1 = x.val.1
    rw [min_eq_left hx]
    ring
  · rfl

theorem expandLeft_continuous : Continuous expandLeft := by
  apply Continuous.subtype_mk
  change Continuous (fun x : StandardDisk => (2 * min x.val.1 0 + 1, x.val.2))
  fun_prop

theorem expandLeft_injective : InjOn expandLeft diskLeft := by
  intro x hx y hy hxy
  have hval := congrArg Subtype.val hxy
  have h₁ := congrArg Prod.fst hval
  have h₂ := congrArg Prod.snd hval
  have hx' : x.val.1 ≤ 0 := hx
  have hy' : y.val.1 ≤ 0 := hy
  change 2 * min x.val.1 0 + 1 = 2 * min y.val.1 0 + 1 at h₁
  rw [min_eq_left hx', min_eq_left hy'] at h₁
  apply Subtype.ext
  exact Prod.ext (by linarith) h₂

noncomputable def reflect (x : StandardDisk) : StandardDisk :=
  ⟨(-x.val.1, x.val.2), by
    have hx := (disk_bounds x.val).mp x.property
    apply (disk_bounds _).mpr
    exact ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, hx.2⟩⟩

theorem reflect_continuous : Continuous reflect := by
  apply Continuous.subtype_mk
  change Continuous (fun x : StandardDisk => (-x.val.1, x.val.2))
  fun_prop

theorem reflect_reflect (x : StandardDisk) : reflect (reflect x) = x := by
  apply Subtype.ext
  simp [reflect]

theorem reflect_injective : Function.Injective reflect := by
  intro x y h
  have h' := congrArg reflect h
  simpa only [reflect_reflect] using h'

theorem reflect_mem_left {x : StandardDisk} (hx : x ∈ diskRight) :
    reflect x ∈ diskLeft := by
  change -x.val.1 ≤ 0
  exact neg_nonpos.mpr hx

theorem reflect_mem_right {x : StandardDisk} (hx : x ∈ diskLeft) :
    reflect x ∈ diskRight := by
  change 0 ≤ -x.val.1
  exact neg_nonneg.mpr hx

noncomputable def leftMap {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk)
    (x : StandardDisk) : ℝ × ℝ := (e.symm (expandLeft x)).val

noncomputable def rightMap {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk)
    (x : StandardDisk) : ℝ × ℝ := leftMap e (reflect x)

theorem leftMap_continuous {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    Continuous (leftMap e) :=
  continuous_subtype_val.comp (e.symm.continuous.comp expandLeft_continuous)

theorem rightMap_continuous {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    Continuous (rightMap e) := (leftMap_continuous e).comp reflect_continuous

theorem leftMap_injective {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    InjOn (leftMap e) diskLeft := by
  intro x hx y hy h
  apply expandLeft_injective hx hy
  apply e.symm.injective
  exact Subtype.ext h

theorem rightMap_injective {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    InjOn (rightMap e) diskRight := by
  intro x hx y hy h
  apply reflect_injective
  exact leftMap_injective e (reflect_mem_left hx) (reflect_mem_left hy) h

theorem leftMap_image {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    leftMap e '' diskLeft = S := by
  ext z
  constructor
  · rintro ⟨x, _, rfl⟩
    exact (e.symm (expandLeft x)).property
  · intro hz
    refine ⟨compressLeft (e ⟨z, hz⟩), compressLeft_mem _, ?_⟩
    simp [leftMap, expandLeft_compressLeft]

theorem rightMap_image {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    rightMap e '' diskRight = S := by
  ext z
  constructor
  · rintro ⟨x, _, rfl⟩
    exact (e.symm (expandLeft (reflect x))).property
  · intro hz
    obtain ⟨x, hx, hxe⟩ := (leftMap_image e).symm ▸ hz
    refine ⟨reflect x, reflect_mem_right hx, ?_⟩
    simpa only [rightMap, reflect_reflect] using hxe

theorem left_half_extension {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    ∃ f : StandardDisk → ℝ × ℝ, ContinuousOn f diskLeft ∧
      InjOn f diskLeft ∧ f '' diskLeft = S :=
  ⟨leftMap e, (leftMap_continuous e).continuousOn, leftMap_injective e, leftMap_image e⟩

theorem right_half_extension {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) :
    ∃ g : StandardDisk → ℝ × ℝ, ContinuousOn g diskRight ∧
      InjOn g diskRight ∧ g '' diskRight = S :=
  ⟨rightMap e, (rightMap_continuous e).continuousOn, rightMap_injective e, rightMap_image e⟩

end HalfDiskCoordinates

namespace SegmentParametrization

/-! Inverting the parametrization requires only a nonconstant coordinate
of the segment, followed by the inverse of the supplied disk chart. -/

noncomputable def coordinate (p q x : ℝ × ℝ) : ℝ :=
  if q.1 = p.1 then (x.2 - p.2) / (q.2 - p.2)
  else (x.1 - p.1) / (q.1 - p.1)

theorem coordinate_continuous (p q : ℝ × ℝ) : Continuous (coordinate p q) := by
  classical
  unfold coordinate
  split_ifs with h
  · fun_prop
  · fun_prop

theorem coordinate_point {p q : ℝ × ℝ} (hpq : p ≠ q) (t : UnitInterval) :
    coordinate p q (point p q t) = (t : ℝ) := by
  classical
  by_cases hx : q.1 = p.1
  · have hy : q.2 ≠ p.2 := by
      intro hy
      exact hpq (Prod.ext hx.symm hy.symm)
    rw [coordinate, if_pos hx]
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    simp only [point, AffineMap.lineMap_apply_module, Prod.snd_add,
      Prod.smul_snd, smul_eq_mul]
    ring
  · rw [coordinate, if_neg hx]
    apply (div_eq_iff (sub_ne_zero.mpr hx)).mpr
    simp only [point, AffineMap.lineMap_apply_module, Prod.fst_add,
      Prod.smul_fst, smul_eq_mul]
    ring

noncomputable def chartCoordinate {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (z : StandardDisk) : ℝ :=
  coordinate p q (e.symm z).val

theorem chartCoordinate_continuous {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) : Continuous (chartCoordinate (p := p) (q := q) e) :=
  (coordinate_continuous p q).comp (continuous_subtype_val.comp e.symm.continuous)

theorem chartCoordinate_param {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q)
    (t : UnitInterval) :
    chartCoordinate (p := p) (q := q) e (chartParam e hS t) = (t : ℝ) := by
  unfold chartCoordinate chartParam
  rw [e.symm_apply_apply]
  exact coordinate_point hpq t

theorem chartCoordinate_mem {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q)
    {z : StandardDisk} (hz : z ∈ chartArc (p := p) (q := q) e) :
    chartCoordinate (p := p) (q := q) e z ∈ Set.Icc 0 1 := by
  rw [← chartParam_range e hS] at hz
  obtain ⟨t, rfl⟩ := hz
  rw [chartCoordinate_param e hS hpq]
  exact t.property

noncomputable def paramIntoArc {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    (t : UnitInterval) : chartArc (p := p) (q := q) e :=
  ⟨chartParam e hS t, by rw [← chartParam_range e hS]; exact ⟨t, rfl⟩⟩

noncomputable def coordinateIntoInterval {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q)
    (z : chartArc (p := p) (q := q) e) : UnitInterval :=
  ⟨chartCoordinate (p := p) (q := q) e z.val,
    chartCoordinate_mem e hS hpq z.property⟩

theorem coordinate_param {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q)
    (t : UnitInterval) : coordinateIntoInterval e hS hpq (paramIntoArc e hS t) = t := by
  apply Subtype.ext
  exact chartCoordinate_param e hS hpq t

theorem param_coordinate {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q)
    (z : chartArc (p := p) (q := q) e) :
    paramIntoArc e hS (coordinateIntoInterval e hS hpq z) = z := by
  obtain ⟨t, ht⟩ : ∃ t, paramIntoArc e hS t = z := by
    have hmem : (z : StandardDisk) ∈ Set.range (chartParam e hS) := by
      rw [chartParam_range e hS]; exact z.property
    obtain ⟨t, ht⟩ := hmem
    exact ⟨t, Subtype.ext ht⟩
  subst ht
  rw [coordinate_param e hS hpq]

/-- Both directions are explicit compositions and arithmetic formulas.
The arc is proved homeomorphic to the interval without assuming that fact. -/
noncomputable def chartArcHomeomorph {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (hpq : p ≠ q) :
    UnitInterval ≃ₜ chartArc (p := p) (q := q) e where
  toFun := paramIntoArc e hS
  invFun := coordinateIntoInterval e hS hpq
  left_inv := coordinate_param e hS hpq
  right_inv := param_coordinate e hS hpq
  continuous_toFun := (chartParam_continuous e hS).subtype_mk _
  continuous_invFun :=
    ((chartCoordinate_continuous e).comp continuous_subtype_val).subtype_mk _

noncomputable def leftArcHomeomorph (r : BoundaryArcRequest) :
    UnitInterval ≃ₜ generatedLeftArc r :=
  chartArcHomeomorph (generatedLeftChart r) (segment_subset_left r) r.p_ne_q

noncomputable def rightArcHomeomorph (r : BoundaryArcRequest) :
    UnitInterval ≃ₜ generatedRightArc r :=
  chartArcHomeomorph (generatedRightChart r) (segment_subset_right r) r.p_ne_q

theorem seam_values_agree (r : BoundaryArcRequest) (t : UnitInterval) :
    ((generatedLeftChart r).symm (leftParam r t)).val =
      ((generatedRightChart r).symm (rightParam r t)).val := by
  simp [leftParam, rightParam, chartParam, intoSet]

/-! What is still missing is a boundary theorem for an arbitrary embedded
disk and a boundary reparametrization that aligns a chosen arc with the
half-square seam. The unrestricted half charts constructed above do not
assert this alignment. The old probe's `Known := true` fields and tests of
list lengths supply no evidence for either assertion. -/

end SegmentParametrization

/-! ## Homology tower for the Jordan Curve separation half

Route: Strickland, *MAS61015 Algebraic Topology*, §21 (a lemma-by-lemma
rendering of Hatcher §2.B).  The mathematical stages are: homeomorphism invariance and
acyclicity; finite-stage support in increasing open unions (Strickland 21.12–21.13);
Mayer–Vietoris splitting for open complements (21.8, 21.11); acyclicity of embedded-cell
complements (21.7); the degree-zero homology computation for an embedded circle in `S²`
(21.1); and transfer back to the plane (21.3).
-/
section HomologyTower


/-- Homology is invariant under homeomorphism. -/
noncomputable def homologyEquivHomeo {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (n : ℕ) :
    Homology n A ≃ₗ[ℤ] Homology n B :=
  homologyEquivOfHomotopyEquiv e.toHomotopyEquiv n

/-- A space is homologically trivial: `H₀ ≅ ℤ` and every `Hₖ₊₁` vanishes. -/
def IsAcyclic (A : Type*) [TopologicalSpace A] : Prop :=
  Nonempty (Homology 0 A ≃ₗ[ℤ] ℤ) ∧ ∀ k : ℕ, Subsingleton (Homology (k + 1) A)

theorem isAcyclic_of_contractible (A : Type*) [TopologicalSpace A]
    [ContractibleSpace A] : IsAcyclic A :=
  ⟨contractible_homology_zero, contractible_homology_succ⟩

theorem IsAcyclic.congr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) (h : IsAcyclic A) : IsAcyclic B := by
  refine ⟨⟨(homologyEquivHomeo e.symm 0).trans h.1.some⟩, fun k => ?_⟩
  have := h.2 k
  exact (homologyEquivHomeo e (k + 1)).symm.injective.subsingleton

/-- `chainsInSet` is monotone in its set argument. -/
theorem chainsInSet_mono {A : Type*} [TopologicalSpace A] {V W : Set A} (h : V ⊆ W)
    (n : ℕ) : chainsInSet V n ≤ chainsInSet W n := by
  refine smallChains_mono ?_
  intro B hB
  rw [Set.mem_singleton_iff] at hB; subst hB
  exact ⟨W, rfl, h⟩

/-- **Strickland 21.12.** For a monotone family of open sets `U`, every chain
supported in `⋃ j, U j` is already supported in some finite stage `U j`. -/
theorem chain_mem_chainsInSet_stage {A : Type*} [TopologicalSpace A]
    (U : ℕ → Set A) (hmono : Monotone U) (hopen : ∀ j, IsOpen (U j)) (n : ℕ)
    {c : SingularChain n A} (hc : c ∈ chainsInSet (⋃ j, U j) n) :
    ∃ j, c ∈ chainsInSet (U j) n := by
  classical
  have hstageMono : Monotone (fun j => chainsInSet (U j) n) :=
    fun a b hab => chainsInSet_mono (hmono hab) n
  refine Submodule.span_induction
    (p := fun c _ => ∃ j, c ∈ chainsInSet (U j) n) ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨σ, ⟨W, hWmem, hσW⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hWmem; subst hWmem
    have hK : IsCompact (Set.range σ) := isCompact_range σ.continuous
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hopen (fun x hx => hσW hx)
    have htne : t.Nonempty := by
      obtain ⟨x, hx⟩ := Set.range_nonempty σ
      obtain ⟨i, hi, _⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact ⟨i, hi⟩
    refine ⟨t.max' htne, small_single_mem _ ⟨U (t.max' htne), rfl, ?_⟩⟩
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact hmono (Finset.le_max' t i hi) hxi
  · exact ⟨0, Submodule.zero_mem _⟩
  · rintro x y _ _ ⟨jx, hjx⟩ ⟨jy, hjy⟩
    exact ⟨max jx jy, Submodule.add_mem _
      (hstageMono (le_max_left _ _) hjx) (hstageMono (le_max_right _ _) hjy)⟩
  · rintro a x _ ⟨j, hj⟩
    exact ⟨j, Submodule.smul_mem _ a hj⟩


/-- Bundled inclusion of one subtype into a larger one. -/
def inclC {A : Type*} [TopologicalSpace A] {V W : Set A} (h : V ⊆ W) : C(↥V, ↥W) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

theorem incl_comp_inclC {A : Type*} [TopologicalSpace A] {V W : Set A} (h : V ⊆ W) :
    (incl W).comp (inclC h) = incl V :=
  ContinuousMap.ext fun _ => rfl

theorem inclC_comp_inclC {A : Type*} [TopologicalSpace A] {V W Z : Set A}
    (h₁ : V ⊆ W) (h₂ : W ⊆ Z) :
    (inclC h₂).comp (inclC h₁) = inclC (h₁.trans h₂) :=
  ContinuousMap.ext fun _ => rfl

theorem homologyClass_eq_zero_iff {Y : Type*} [TopologicalSpace Y] (n : ℕ)
    (c : SingularChain n Y) (hc : c ∈ cycles (X := Y) n) :
    homologyClass n c hc = 0 ↔ c ∈ boundaries (X := Y) n := by
  rw [homologyClass, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨d, hd⟩ => ⟨d, hd⟩, fun ⟨d, hd⟩ => ⟨d, hd⟩⟩

/-- **Strickland 21.13.** A homology class over the first stage `U 0` that
dies in the homology of `⋃ j, U j` already dies over some finite stage `U j`. -/
theorem homology_image_zero_stage {A : Type*} [TopologicalSpace A]
    (U : ℕ → Set A) (hmono : Monotone U) (hopen : ∀ j, IsOpen (U j)) (n : ℕ)
    (c₀ : SingularChain n ↥(U 0)) (hc₀ : c₀ ∈ cycles (X := ↥(U 0)) n)
    (hz : homologyMap n (inclC (Set.subset_iUnion U 0)) (homologyClass n c₀ hc₀) = 0) :
    ∃ j, homologyMap n (inclC (hmono (Nat.zero_le j)))
        (homologyClass n c₀ hc₀) = 0 := by
  classical
  have h0W : U 0 ⊆ ⋃ j, U j := Set.subset_iUnion U 0
  -- unpack `hz` : a bounding chain `d` in `↥(⋃ j, U j)`
  rw [homologyMap_homologyClass, homologyClass_eq_zero_iff] at hz
  obtain ⟨d, hd⟩ := hz            -- hd : chainBoundary n d = chainMap n (inclC h0W) c₀
  -- transport to ambient `A`
  set C₀ : SingularChain n A := chainMap n (incl (U 0)) c₀ with hC₀
  set D : SingularChain (n + 1) A := chainMap (n + 1) (incl (⋃ j, U j)) d with hD
  have hCW : chainMap n (incl (⋃ j, U j)) (chainMap n (inclC h0W) c₀) = C₀ := by
    have key : chainMap n ((incl (⋃ j, U j)).comp (inclC h0W)) c₀ = C₀ := by
      rw [incl_comp_inclC, hC₀]
    rw [chainMap_comp] at key
    simpa only [LinearMap.comp_apply] using key
  have hpartialD : chainBoundary (X := A) n D = C₀ := by
    have hnat := LinearMap.congr_fun
      (chainMap_boundary (X := ↥(⋃ j, U j)) n (incl (⋃ j, U j))) d
    simp only [LinearMap.comp_apply] at hnat
    rw [hD, ← hnat, hd, hCW]
  have hDmem : D ∈ chainsInSet (⋃ j, U j) (n + 1) := by
    rw [← range_chainMap_incl (⋃ j, U j) (n + 1)]
    exact ⟨d, rfl⟩
  obtain ⟨j, hDj⟩ := chain_mem_chainsInSet_stage U hmono hopen (n + 1) hDmem
  -- pull `D` back to a chain `d'` over `↥(U j)`
  rw [← range_chainMap_incl (U j) (n + 1)] at hDj
  obtain ⟨d', hd'⟩ := hDj          -- hd' : chainMap (n+1) (incl (U j)) d' = D
  -- the transported cycle over `↥(U j)`
  set cj : SingularChain n ↥(U j) := chainMap n (inclC (hmono (Nat.zero_le j))) c₀ with hcj
  have hcjC : chainMap n (incl (U j)) cj = C₀ := by
    have key : chainMap n ((incl (U j)).comp (inclC (hmono (Nat.zero_le j)))) c₀ = C₀ := by
      rw [incl_comp_inclC, hC₀]
    rw [chainMap_comp] at key
    rw [hcj]
    simpa only [LinearMap.comp_apply] using key
  have hpartial_d' : chainBoundary (X := ↥(U j)) n d' = cj := by
    apply chainMap_incl_injective (U j) n
    have hb := LinearMap.congr_fun (chainMap_boundary (X := ↥(U j)) n (incl (U j))) d'
    simp only [LinearMap.comp_apply] at hb
    rw [hb, hd', hpartialD, hcjC]
  refine ⟨j, ?_⟩
  rw [homologyMap_homologyClass, homologyClass_eq_zero_iff]
  exact ⟨d', by rw [hpartial_d', hcj]⟩

/-! ### A naturality-aware Mayer–Vietoris window for open complements

/-! **Plain-language purpose of this block.**
Mayer–Vietoris is homological inclusion–exclusion. For X = U ∪ V, homology groups of U ∩ V, U, V,
and X are linked by an exact sequence. Exactness means: at every stage, precisely the elements
killed by the next map are those produced by the preceding map.
-/

The file's `OrdinaryMayerVietoris` proves abstract exactness but threads its comparison
equivalences through `Classical.choice`, so `ordinaryMayerVietorisAntiDiagonalOfEquivs` cannot be
identified with the honest inclusion-induced pair `(i_*, -j_*)`.  Here we rebuild the
window from the *concrete* equivalences `chainsInSetHomologyEquiv` /
`mvPairHomologyProductEquiv` and prove that identification. -/

section NaturalWindow

variable {A : Type} [TopologicalSpace A]

/-- Inclusion-induced cycle map on chains-in-set, for `U ⊆ W`. -/
noncomputable def cishCycleMap {U W : Set A} (hUW : U ⊆ W) (n : ℕ) :
    chainsInSetCycles U n →ₗ[ℤ] chainsInSetCycles W n :=
  ((chainsInSetInclusion hUW n).domRestrict (chainsInSetCycles U n)).codRestrict
    (chainsInSetCycles W n) (by
      intro c
      cases n with
      | zero => trivial
      | succ n =>
        change chainsInSetBoundary W n
          (chainsInSetInclusion hUW (n + 1) (c : chainsInSet U (n + 1))) = 0
        have hb := LinearMap.congr_fun (chainsInSetInclusion_boundary hUW n)
          (c : chainsInSet U (n + 1))
        simp only [LinearMap.comp_apply] at hb
        have hc : chainsInSetBoundary U n (c : chainsInSet U (n + 1)) = 0 := c.property
        rw [hb, hc, map_zero])

@[simp] lemma chainsInSetInclusion_coe {U V : Set A} (hUV : U ⊆ V) (n : ℕ)
    (c : chainsInSet U n) :
    ((chainsInSetInclusion hUV n c : chainsInSet V n) : SingularChain n A) = c := rfl

@[simp] theorem cishCycleMap_coe {U W : Set A} (hUW : U ⊆ W) (n : ℕ)
    (c : chainsInSetCycles U n) :
    (((cishCycleMap hUW n c : chainsInSetCycles W n) : chainsInSet W n) : SingularChain n A)
      = (((c : chainsInSetCycles U n) : chainsInSet U n) : SingularChain n A) := by
  show (((chainsInSetInclusion hUW n ((c : chainsInSetCycles U n) : chainsInSet U n))
      : chainsInSet W n) : SingularChain n A) = _
  rw [chainsInSetInclusion_coe]

/-- Inclusion-induced map on chains-in-set homology, `U ⊆ W`. -/
noncomputable def cishInclusion {U W : Set A} (hUW : U ⊆ W) (n : ℕ) :
    ChainsInSetHomology U n →ₗ[ℤ] ChainsInSetHomology W n :=
  Submodule.mapQ _ _ (cishCycleMap hUW n) (by
    rintro c ⟨d, hd⟩
    refine ⟨chainsInSetInclusion hUW (n + 1) d, ?_⟩
    apply Subtype.ext
    have hb := LinearMap.congr_fun (chainsInSetInclusion_boundary hUW n) d
    simp only [LinearMap.comp_apply] at hb
    have hval : ((chainsInSetBoundary U n d : chainsInSet U n) : SingularChain n A)
        = (((c : chainsInSetCycles U n) : chainsInSet U n) : SingularChain n A) :=
      congrArg Subtype.val hd
    calc ((chainsInSetBoundary W n (chainsInSetInclusion hUW (n + 1) d)
            : chainsInSet W n) : SingularChain n A)
        = ((chainsInSetInclusion hUW n (chainsInSetBoundary U n d)
            : chainsInSet W n) : SingularChain n A) := by rw [hb]
      _ = ((chainsInSetBoundary U n d : chainsInSet U n) : SingularChain n A) :=
            chainsInSetInclusion_coe hUW n _
      _ = (((c : chainsInSetCycles U n) : chainsInSet U n) : SingularChain n A) := hval
      _ = (((cishCycleMap hUW n c : chainsInSetCycles W n) : chainsInSet W n) : SingularChain n A) :=
            (cishCycleMap_coe hUW n c).symm)

@[simp] theorem cishInclusion_mk {U W : Set A} (hUW : U ⊆ W) (n : ℕ)
    (c : chainsInSetCycles U n) :
    cishInclusion hUW n (Submodule.Quotient.mk c)
      = Submodule.Quotient.mk (cishCycleMap hUW n c) := rfl

/-- Representative form of `chainsInSetHomologyEquiv`: on the class of a chains-in-set
cycle `y`, it is the ordinary class of `chainEquiv⁻¹ y`. -/
theorem chainsInSetHomologyEquiv_mk (W : Set A) (n : ℕ) (y : chainsInSetCycles W n)
    (hr : ((chainEquiv W n).symm ((y : chainsInSet W n)) : SingularChain n ↥W) ∈ cycles (X := ↥W) n) :
    chainsInSetHomologyEquiv W n (Submodule.Quotient.mk y)
      = homologyClass n ((chainEquiv W n).symm ((y : chainsInSet W n))) hr := by
  unfold chainsInSetHomologyEquiv
  rw [Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  apply congrArg
  apply Subtype.ext
  rfl

theorem chainEquivSymm_isCycle (W : Set A) (n : ℕ) (y : chainsInSetCycles W n) :
    ((chainEquiv W n).symm ((y : chainsInSet W n)) : SingularChain n ↥W) ∈ cycles (X := ↥W) n := by
  cases n with
  | zero => trivial
  | succ k =>
    show chainBoundary (X := ↥W) k ((chainEquiv W (k + 1)).symm ((y : chainsInSet W (k + 1)))) = 0
    apply (chainEquiv W k).injective
    rw [map_zero, chainEquiv_boundary, LinearEquiv.apply_symm_apply]
    exact LinearMap.mem_ker.mp y.property

/-- **Naturality of `chainsInSetHomologyEquiv`** (concrete comparison equivalence): it
intertwines the chains-in-set inclusion with the honest inclusion-induced homology map. -/
theorem chainsInSetHomologyEquiv_natural {U W : Set A} (hUW : U ⊆ W) (n : ℕ)
    (z : ChainsInSetHomology U n) :
    chainsInSetHomologyEquiv W n (cishInclusion hUW n z)
      = homologyMap n (inclC hUW) (chainsInSetHomologyEquiv U n z) := by
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    rw [cishInclusion_mk,
      chainsInSetHomologyEquiv_mk W n _ (chainEquivSymm_isCycle W n _),
      chainsInSetHomologyEquiv_mk U n y (chainEquivSymm_isCycle U n y),
      homologyMap_homologyClass]
    -- both classes have representatives with equal image under `chainMap n (incl W)`
    apply (Submodule.Quotient.eq _).mpr
    have hLHS : chainMap n (incl W)
        ((chainEquiv W n).symm ((cishCycleMap hUW n y : chainsInSetCycles W n)
          : chainsInSet W n)) = ((y : chainsInSet U n) : SingularChain n A) := by
      rw [← chainEquiv_coe, LinearEquiv.apply_symm_apply, cishCycleMap_coe]
    have hRHS : chainMap n (incl W)
        (chainMap n (inclC hUW) ((chainEquiv U n).symm ((y : chainsInSet U n))))
        = ((y : chainsInSet U n) : SingularChain n A) := by
      rw [← LinearMap.comp_apply, ← chainMap_comp, incl_comp_inclC,
        ← chainEquiv_coe, LinearEquiv.apply_symm_apply]
    have hEq : (chainEquiv W n).symm ((cishCycleMap hUW n y : chainsInSetCycles W n)
          : chainsInSet W n)
        = chainMap n (inclC hUW) ((chainEquiv U n).symm ((y : chainsInSet U n))) :=
      chainMap_incl_injective W n (by rw [hLHS, hRHS])
    rw [Submodule.mem_comap]
    show ((chainEquiv W n).symm ((cishCycleMap hUW n y : chainsInSetCycles W n)
        : chainsInSet W n))
      - chainMap n (inclC hUW) ((chainEquiv U n).symm ((y : chainsInSet U n)))
      ∈ boundaries (X := ↥W) n
    rw [hEq, sub_self]
    exact Submodule.zero_mem _

/-- The concrete naturality-aware window. -/
noncomputable def natWindow (U V : Set A)
    (hUV : SmallChainsComputeHomology (pairCover U V)) (n : ℕ) :
    OrdinaryMayerVietorisWindowEquivs U V n where
  inter := chainsInSetHomologyEquiv (U ∩ V) n
  pair := (mvPairHomologyProductEquiv U V n).trans
    ((chainsInSetHomologyEquiv U n).prodCongr (chainsInSetHomologyEquiv V n))
  small := mvSmallOrdinaryHomologyEquiv U V n hUV

noncomputable def natData (U V : Set A)
    (hUV : SmallChainsComputeHomology (pairCover U V)) :
    OrdinaryMayerVietorisAllDegreeComparisonData U V :=
  fun n => natWindow U V hUV n

/-- `mvPairHomologyProductEquiv` on a class is the pair of coordinate classes. -/
theorem mvPairHomologyProductEquiv_mk (U V : Set A) (n : ℕ) (p : mvPairCycles U V n) :
    mvPairHomologyProductEquiv U V n (Submodule.Quotient.mk p)
      = (Submodule.Quotient.mk (mvPairCyclesProductEquiv U V n p).1,
         Submodule.Quotient.mk (mvPairCyclesProductEquiv U V n p).2) := rfl

/-- The anti-diagonal cycle map splits into the two chains-in-set inclusions. -/
theorem mvAntiDiagonalCycleMap_fst (U V : Set A) (n : ℕ) (c : chainsInSetCycles (U ∩ V) n) :
    (mvPairCyclesProductEquiv U V n (mvAntiDiagonalCycleMap U V n c)).1
      = cishCycleMap Set.inter_subset_left n c := by
  apply Subtype.ext; rfl

theorem mvAntiDiagonalCycleMap_snd (U V : Set A) (n : ℕ) (c : chainsInSetCycles (U ∩ V) n) :
    (mvPairCyclesProductEquiv U V n (mvAntiDiagonalCycleMap U V n c)).2
      = - cishCycleMap Set.inter_subset_right n c := by
  apply Subtype.ext; rfl

/-- **Naturality of the anti-diagonal.**  On the natural window, the conjugated
anti-diagonal map is the honest inclusion-induced pair, with a sign on the right. -/
theorem ordinaryMayerVietorisAntiDiagonalOfEquivs_natWindow (U V : Set A)
    (hUV : SmallChainsComputeHomology (pairCover U V)) (n : ℕ)
    (z : Homology n ↥(U ∩ V)) :
    ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV n) z
      = (homologyMap n (inclC Set.inter_subset_left) z,
         - homologyMap n (inclC Set.inter_subset_right) z) := by
  obtain ⟨w, rfl⟩ := (chainsInSetHomologyEquiv (U ∩ V) n).surjective z
  induction w using Submodule.Quotient.induction_on with
  | H c =>
    rw [ordinaryMayerVietorisAntiDiagonalOfEquivs, linearMapConjugate_apply]
    have hsym : (natWindow U V hUV n).inter.symm
        (chainsInSetHomologyEquiv (U ∩ V) n (Submodule.Quotient.mk c))
        = Submodule.Quotient.mk c := by
      show (chainsInSetHomologyEquiv (U ∩ V) n).symm
        (chainsInSetHomologyEquiv (U ∩ V) n (Submodule.Quotient.mk c)) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [hsym, mvAntiDiagonalHomology_mk]
    show ((chainsInSetHomologyEquiv U n).prodCongr (chainsInSetHomologyEquiv V n))
      (mvPairHomologyProductEquiv U V n
        (Submodule.Quotient.mk (mvAntiDiagonalCycleMap U V n c))) = _
    rw [mvPairHomologyProductEquiv_mk, mvAntiDiagonalCycleMap_fst, mvAntiDiagonalCycleMap_snd]
    have hneg : (Submodule.Quotient.mk (- cishCycleMap Set.inter_subset_right n c)
          : ChainsInSetHomology V n)
        = - Submodule.Quotient.mk (cishCycleMap Set.inter_subset_right n c) := by
      rw [← Submodule.Quotient.mk_neg]
    rw [hneg, ← cishInclusion_mk Set.inter_subset_left n c,
      ← cishInclusion_mk Set.inter_subset_right n c]
    simp only [LinearEquiv.prodCongr_apply, LinearEquiv.coe_coe, Prod.map_apply, map_neg,
      chainsInSetHomologyEquiv_natural]

/-- **Strickland 21.11.** If the ambient is acyclic then the honest pair
`(i_*, j_*)` on the intersection is injective. -/
theorem mvPair_injective_of_acyclic (U V : Set A)
    (hUo : IsOpen U) (hVo : IsOpen V) (hcov : U ∪ V = Set.univ)
    (hac : IsAcyclic A) (n : ℕ) :
    Function.Injective (fun z : Homology n ↥(U ∩ V) =>
      (homologyMap n (inclC Set.inter_subset_left) z,
       homologyMap n (inclC Set.inter_subset_right) z)) := by
  classical
  have hcompute := smallChainsComputeHomology_holds (X := A)
  have hUV : SmallChainsComputeHomology (pairCover U V) := by
    obtain ⟨hopen, hcov'⟩ := pairCover_isOpenCover
      hUo hVo (le_of_eq hcov.symm)
    exact hcompute (pairCover U V) hopen hcov'
  let degreeWindow : OrdinaryMayerVietorisTwoDegreeEquivs U V n :=
    { deg := natWindow U V hUV n, succ := natWindow U V hUV (n + 1) }
  have intersectionExact :
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs degreeWindow.deg) =
        LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs degreeWindow) := by
    exact ordinaryMayerVietoris_exact_at_inter_of_equivs degreeWindow
  have hconn0 : LinearMap.range
      (ordinaryMayerVietorisConnectingOfEquivs
        degreeWindow) = ⊥ := by
    have hss : Subsingleton (Homology (n + 1) A) := hac.2 n
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  have hkerbot : LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (natData U V hUV n)) = ⊥ := by
    change LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs degreeWindow.deg) = ⊥
    rw [intersectionExact, hconn0]
  have hinj : Function.Injective (ordinaryMayerVietorisAntiDiagonalOfEquivs (natData U V hUV n)) :=
    LinearMap.ker_eq_bot.mp hkerbot
  intro z z' hzz'
  simp only [Prod.mk.injEq] at hzz'
  apply hinj
  show ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV n) z
    = ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV n) z'
  rw [ordinaryMayerVietorisAntiDiagonalOfEquivs_natWindow, ordinaryMayerVietorisAntiDiagonalOfEquivs_natWindow,
    hzz'.1, hzz'.2]

end NaturalWindow

namespace CircleRank


/-! Compute the degree-zero kernel explicitly, rather than inferring its
rank from the abstract existence of a Mayer--Vietoris sequence. -/

theorem bool_expansion (c : Bool →₀ ℤ) :
    c = Finsupp.single false (c false) + Finsupp.single true (c true) := by
  ext b
  cases b <;> simp

theorem bool_augmentation (c : Bool →₀ ℤ) :
    augX c = c false + c true := by
  conv_lhs => rw [bool_expansion c]
  rw [map_add, augX_single, augX_single]

noncomputable def boolKernelEquiv :
    LinearMap.ker (augX (X := Bool)) ≃ₗ[ℤ] ℤ where
  toFun c := c.val false
  invFun z := ⟨Finsupp.single false z + Finsupp.single true (-z), by
    change augX _ = 0
    rw [map_add, augX_single, augX_single]
    exact add_neg_cancel z⟩
  left_inv c := by
    apply Subtype.ext
    have hc : c.val false + c.val true = 0 := by
      rw [← bool_augmentation]
      exact c.property
    ext b
    cases b
    · simp
    · simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (true:Bool) ≠ false),
        Finsupp.single_eq_same, zero_add]
      omega
  right_inv z := by simp
  map_add' c d := rfl
  map_smul' z c := rfl

noncomputable def reducedBoolEquiv : reducedZero Bool ≃ₗ[ℤ] ℤ :=
  (reducedZeroEquiv (X := Bool)).trans boolKernelEquiv

/-- Restrict a homotopy-induced homology equivalence to augmentation kernels.
The augmentation equations come from the actual maps on singular chains. -/
noncomputable def reducedHomotopyEquiv {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (h : ContinuousMap.HomotopyEquiv X Y) : reducedZero X ≃ₗ[ℤ] reducedZero Y where
  toFun z := ⟨homologyMap 0 h.toFun z.val, by
    change descendedAugmentation (homologyMap 0 h.toFun z.val) = 0
    rw [descendedAugmentation_homologyMap]
    exact z.property⟩
  invFun z := ⟨homologyMap 0 h.invFun z.val, by
    change descendedAugmentation (homologyMap 0 h.invFun z.val) = 0
    rw [descendedAugmentation_homologyMap]
    exact z.property⟩
  left_inv z := by
    apply Subtype.ext
    exact (homologyEquivOfHomotopyEquiv h 0).symm_apply_apply z.val
  right_inv z := by
    apply Subtype.ext
    exact (homologyEquivOfHomotopyEquiv h 0).apply_symm_apply z.val
  map_add' x y := by apply Subtype.ext; exact map_add _ _ _
  map_smul' a x := by apply Subtype.ext; exact map_smul _ _ _

theorem natural_kernel_eq_reduced {X : Type} [TopologicalSpace X]
    (U V : Set X) (hUV : SmallChainsComputeHomology (pairCover U V))
    [ContractibleSpace ↥U] [ContractibleSpace ↥V] :
    LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV 0)) =
      reducedZero ↥(U ∩ V) := by
  ext z
  change ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV 0) z = 0 ↔
    descendedAugmentation z = 0
  rw [ordinaryMayerVietorisAntiDiagonalOfEquivs_natWindow]
  constructor
  · intro hz
    have hleft : homologyMap 0 (inclC (Set.inter_subset_left : U ∩ V ⊆ U)) z = 0 :=
      congrArg Prod.fst hz
    have haug := congrArg (descendedAugmentation (X := ↥U)) hleft
    simpa only [descendedAugmentation_homologyMap, map_zero] using haug
  · intro hz
    show (homologyMap 0 (inclC (Set.inter_subset_left : U ∩ V ⊆ U)) z,
        -(homologyMap 0 (inclC (Set.inter_subset_right : U ∩ V ⊆ V)) z)) = (0, 0)
    apply Prod.ext
    · apply descendedAugmentation_injective
      rw [descendedAugmentation_homologyMap, hz, map_zero]
    · have hright : homologyMap 0 (inclC (Set.inter_subset_right : U ∩ V ⊆ V)) z = 0 := by
        apply descendedAugmentation_injective
        rw [descendedAugmentation_homologyMap, hz, map_zero]
      simp [hright]

/-- Any explicit homotopy equivalence of the intersection with two points
now supplies the required kernel equivalence, including augmentation. -/
noncomputable def kernelEquivOfTwoPoints {X : Type} [TopologicalSpace X]
    (U V : Set X) (hUV : SmallChainsComputeHomology (pairCover U V))
    [ContractibleSpace ↥U] [ContractibleSpace ↥V]
    (h : ContinuousMap.HomotopyEquiv ↥(U ∩ V) Bool) :
    LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV 0)) ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofEq _ _ (natural_kernel_eq_reduced U V hUV)).trans
    ((reducedHomotopyEquiv h).trans reducedBoolEquiv)


theorem zeroSphere_coordinate (x : ↥(Sph 0)) :
    x.val 0 = 1 ∨ x.val 0 = -1 := by
  have hx := x.property
  change x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 at hx
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hx
  have hs : (x.val 0) ^ 2 = (1 : ℝ) ^ 2 := by simpa using hx
  exact (sq_eq_sq_iff_eq_or_eq_neg).mp hs

noncomputable def zeroSpherePoint (b : Bool) : ↥(Sph 0) :=
  ⟨EuclideanSpace.single (0 : Fin 1) (if b then (1 : ℝ) else -1), by
    cases b <;> simp [Sph, Metric.mem_sphere, dist_zero_right]⟩

noncomputable def zeroSphereEquiv : ↥(Sph 0) ≃ Bool := by
  classical
  exact
    { toFun := fun x => decide (x.val 0 = 1)
      invFun := zeroSpherePoint
      left_inv := by
        intro x
        rcases zeroSphere_coordinate x with hx | hx
        · apply Subtype.ext
          ext i
          fin_cases i
          simp only [zeroSpherePoint]
          split_ifs with hcase
          · simp_all
          · simp only [decide_eq_true_eq] at hcase
            exact absurd hx hcase
        · have hx' : x.val 0 ≠ 1 := by rw [hx]; norm_num
          apply Subtype.ext
          ext i
          fin_cases i
          simp only [zeroSpherePoint]
          split_ifs with hcase
          · simp only [decide_eq_true_eq] at hcase
            exact absurd hcase hx'
          · simp_all
      right_inv := by
        intro b
        cases b <;> norm_num [zeroSpherePoint] }

noncomputable def zeroSphereHomeomorph : ↥(Sph 0) ≃ₜ Bool := by
  letI : Fintype ↥(Sph 0) := Fintype.ofEquiv Bool zeroSphereEquiv.symm
  letI : DiscreteTopology ↥(Sph 0) := inferInstance
  exact
    { toEquiv := zeroSphereEquiv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }

/-- The punctured-circle intersection retracts onto the equatorial 0-sphere.
This uses the existing explicit retraction, so augmentation compatibility
is inherited from its actual continuous maps. -/
noncomputable def intersectionTwoPoints :
    ContinuousMap.HomotopyEquiv ↥(U 1 ∩ V 1) Bool :=
  (hookup 1).toHomotopyEquiv.trans
    ((homotopyEquiv
      (uVec 1)
      (uVec_norm 1)).trans
      ((equHomeoStdSphere
        (uVec 1)
        (uVec_norm 1) 1).toHomotopyEquiv.trans
        zeroSphereHomeomorph.toHomotopyEquiv))

noncomputable def circleKernelEquiv
    (hUV : SmallChainsComputeHomology (pairCover (U 1) (V 1))) :
    LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow (U 1) (V 1) hUV 0)) ≃ₗ[ℤ] ℤ := by
  letI : ContractibleSpace ↥(U 1) := contractible_U 1
  letI : ContractibleSpace ↥(V 1) := contractible_V 1
  exact kernelEquivOfTwoPoints (U 1) (V 1) hUV intersectionTwoPoints

/-- Degree-local assembly of `H₁(S¹) = ℤ`; no recursive sphere-complement
theorem and no planar invariance-of-domain theorem enters this proof. -/
theorem circleHomologyOne : Nonempty (Homology 1 ↥(Sph 1) ≃ₗ[ℤ] ℤ) := by
  classical
  obtain ⟨hopen, hcover⟩ := pairCover_isOpenCover
    (isOpen_U 1) (isOpen_V 1) (subset_union_UV 1)
  have hUV := smallChainsComputeHomology_holds
    (pairCover (U 1) (V 1)) hopen hcover
  let window : OrdinaryMayerVietorisTwoDegreeEquivs (U 1) (V 1) 0 :=
    ⟨natWindow (U 1) (V 1) hUV 0, natWindow (U 1) (V 1) hUV 1⟩
  letI : ContractibleSpace ↥(U 1) := contractible_U 1
  letI : ContractibleSpace ↥(V 1) := contractible_V 1
  letI : Subsingleton (Homology 1 ↥(U 1)) := contractible_homology_succ 0
  letI : Subsingleton (Homology 1 ↥(V 1)) := contractible_homology_succ 0
  have hsum : LinearMap.range (ordinaryMayerVietorisSumOfEquivs window.succ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  have hi : Function.Injective (ordinaryMayerVietorisConnectingOfEquivs window) := by
    apply LinearMap.ker_eq_bot.mp
    rw [ordinaryMayerVietoris_exact_at_small_of_equivs window, hsum]
  have hr : LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs window) =
      LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs window.deg) :=
    (ordinaryMayerVietoris_exact_at_inter_of_equivs window).symm
  exact ⟨(LinearEquiv.ofInjective _ hi).trans
    ((LinearEquiv.ofEq _ _ hr).trans (circleKernelEquiv hUV))⟩

end CircleRank

/-! ### Embedded-cell complements and Brouwer invariance of domain in the plane

/-! **Plain-language purpose of this block.**
This block converts algebraic degree-zero homology into statements about path components of a
complement. Ordinary H₀ has one ℤ-generator per path component; reduced H₀ removes one global
generator. Thus reduced H₀ ≅ ℤ is the algebraic signature of two components once the comparison
theorem is available.
-/

Skeleton of the full development.  `Ω := ↥(Sph 2)`.

* `embeddedCellComplementAcyclic` (Thm 21.7): `Ω ∖ (embedded k-cell)` is acyclic — induction on `k`, bisection.
* `sphereEmbeddedCircleComplementHomology` (Thm 21.1, k=1): `Ω ∖ (embedded S¹)` has `H₀ ≅ ℤ²` (two components).
* `openImageOfBallEmbedding` (Prop 21.15): `f : closedBall → Ω` cont. inj.
  ⇒ `f '' ball` is open.
* `planarIoD`: `h : U ⊆ ℝ² open → ℝ²` cont. inj. ⇒ `h '' U` open.
* `disk_chart_maps_frontier_to_sphere` (2b): `e : S ≃ₜ StandardDisk`
  ⇒ `e` sends `frontier S` into `sphere 0 1`.
-/
section PlanarIoD

open Topology Filter

/-- Ambient 2-sphere as a type. -/
abbrev Ω : Type := ↥(Sph 2)

instance : CompactSpace Ω := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-- The `k`-cube. -/
abbrev Cube (k : ℕ) : Type := Fin k → unitInterval

instance (k : ℕ) : CompactSpace (Cube k) := by
  unfold Cube; infer_instance

/-- Nested-complement comparison homeomorphism (`F ⊆ E`):
`{x ∈ Ω∖F | x ∉ E} ≃ₜ Ω ∖ E`. -/
noncomputable def relComplHomeo {E F : Set Ω} (hFE : F ⊆ E) :
    ↥({x : ↥(Fᶜ : Set Ω) | (x : Ω) ∉ E}) ≃ₜ ↥(Eᶜ : Set Ω) where
  toFun x := ⟨(x.1 : Ω), x.2⟩
  invFun y := ⟨⟨y.1, fun hF => y.2 (hFE hF)⟩, y.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv y := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _

/-- `Ω ∖ E ↪ Ω ∖ F` for `F ⊆ E`. -/
noncomputable def complIncl {E F : Set Ω} (hFE : F ⊆ E) :
    C(↥(Eᶜ : Set Ω), ↥(Fᶜ : Set Ω)) :=
  inclC (Set.compl_subset_compl.mpr hFE)

/-- `homologyEquivHomeo` is `homologyMap` of the underlying continuous map. -/
theorem homologyEquivHomeo_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) :
    (homologyEquivHomeo e m : Homology m X →ₗ[ℤ] Homology m Y)
      = homologyMap m (⟨e, e.continuous⟩ : C(X, Y)) := rfl

/-- Naturality of `homologyMap` under a commuting square of continuous maps. -/
theorem homologyMap_square {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] (m : ℕ)
    (a : C(X, Y)) (b : C(Y, W)) (c : C(X, Z)) (d : C(Z, W))
    (h : b.comp a = d.comp c) :
    (homologyMap m b).comp (homologyMap m a) = (homologyMap m d).comp (homologyMap m c) := by
  rw [← homologyMap_comp, ← homologyMap_comp, h]

/-- `homologyMap` of a homeomorphism's underlying map is injective. -/
theorem homologyMap_homeo_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : ℕ) :
    Function.Injective (homologyMap m (⟨e, e.continuous⟩ : C(X, Y))) := by
  rw [← homologyEquivHomeo_eq e m]; exact (homologyEquivHomeo e m).injective

/-- **Strickland 21.11 for a bisected cell.** -/
theorem mvSplit {Y Z : Set Ω} (hY : IsClosed Y) (hZ : IsClosed Z)
    (hInter : IsAcyclic ↥(((Y ∩ Z)ᶜ) : Set Ω)) (m : ℕ)
    (u : Homology m ↥(((Y ∪ Z)ᶜ) : Set Ω)) (hu : u ≠ 0) :
    homologyMap m (complIncl (Set.subset_union_left : Y ⊆ Y ∪ Z)) u ≠ 0 ∨
      homologyMap m (complIncl (Set.subset_union_right : Z ⊆ Y ∪ Z)) u ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨hL, hR⟩ := hcon
  set U : Set (↥(((Y ∩ Z)ᶜ) : Set Ω)) := {x | (x : Ω) ∉ Y} with hUdef
  set V : Set (↥(((Y ∩ Z)ᶜ) : Set Ω)) := {x | (x : Ω) ∉ Z} with hVdef
  have hUo : IsOpen U := by
    have h : U = Subtype.val ⁻¹' (Yᶜ) := by ext x; simp [hUdef, Set.mem_compl_iff]
    rw [h]; exact hY.isOpen_compl.preimage continuous_subtype_val
  have hVo : IsOpen V := by
    have h : V = Subtype.val ⁻¹' (Zᶜ) := by ext x; simp [hVdef, Set.mem_compl_iff]
    rw [h]; exact hZ.isOpen_compl.preimage continuous_subtype_val
  have hcov : U ∪ V = Set.univ := by
    ext x
    simp only [hUdef, hVdef, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    have hx : (x : Ω) ∉ Y ∩ Z := x.2
    rw [Set.mem_inter_iff, not_and_or] at hx; exact hx
  have hInj := mvPair_injective_of_acyclic U V hUo hVo hcov hInter m
  have hUeq : U = {x : ↥(((Y ∩ Z)ᶜ) : Set Ω) | (x : Ω) ∉ Y} := rfl
  have hVeq : V = {x : ↥(((Y ∩ Z)ᶜ) : Set Ω) | (x : Ω) ∉ Z} := rfl
  have hUVeq : (U ∩ V : Set _) = {x : ↥(((Y ∩ Z)ᶜ) : Set Ω) | (x : Ω) ∉ Y ∪ Z} := by
    ext x; simp only [hUdef, hVdef, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union, not_or]
  set eU : ↥U ≃ₜ ↥(Yᶜ : Set Ω) :=
    (Homeomorph.setCongr hUeq).trans (relComplHomeo (Set.inter_subset_left)) with heU
  set eV : ↥V ≃ₜ ↥(Zᶜ : Set Ω) :=
    (Homeomorph.setCongr hVeq).trans (relComplHomeo (Set.inter_subset_right)) with heV
  set eUV : ↥(U ∩ V) ≃ₜ ↥(((Y ∪ Z)ᶜ) : Set Ω) :=
    (Homeomorph.setCongr hUVeq).trans
      (relComplHomeo (Set.inter_subset_left.trans Set.subset_union_left)) with heUV
  set w : Homology m ↥(U ∩ V) :=
    homologyMap m (⟨eUV.symm, eUV.symm.continuous⟩ : C(_, _)) u with hw
  have hUVcancel : (⟨eUV, eUV.continuous⟩ : C(_, _)).comp
      (⟨eUV.symm, eUV.symm.continuous⟩ : C(_, _)) = ContinuousMap.id _ := by
    apply ContinuousMap.ext; intro x; exact eUV.apply_symm_apply x
  have hcancel : homologyMap m (⟨eUV, eUV.continuous⟩ : C(_, _)) w = u := by
    rw [hw, ← LinearMap.comp_apply, ← homologyMap_comp, hUVcancel, homologyMap_id,
      LinearMap.id_apply]
  have natL : homologyMap m (⟨eU, eU.continuous⟩ : C(↥U, _))
      (homologyMap m (inclC (Set.inter_subset_left)) w)
      = homologyMap m (complIncl (Set.subset_union_left : Y ⊆ Y ∪ Z)) u := by
    have hsq : (⟨eU, eU.continuous⟩ : C(↥U, _)).comp (inclC (Set.inter_subset_left))
        = (complIncl (Set.subset_union_left : Y ⊆ Y ∪ Z)).comp
            (⟨eUV, eUV.continuous⟩ : C(_, _)) := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
    have hh := congrArg (fun L => L w)
      (homologyMap_square m (inclC (Set.inter_subset_left)) (⟨eU, eU.continuous⟩)
        (⟨eUV, eUV.continuous⟩) (complIncl (Set.subset_union_left : Y ⊆ Y ∪ Z)) hsq)
    simp only [LinearMap.comp_apply] at hh
    rw [hh, hcancel]
  have natR : homologyMap m (⟨eV, eV.continuous⟩ : C(↥V, _))
      (homologyMap m (inclC (Set.inter_subset_right)) w)
      = homologyMap m (complIncl (Set.subset_union_right : Z ⊆ Y ∪ Z)) u := by
    have hsq : (⟨eV, eV.continuous⟩ : C(↥V, _)).comp (inclC (Set.inter_subset_right))
        = (complIncl (Set.subset_union_right : Z ⊆ Y ∪ Z)).comp
            (⟨eUV, eUV.continuous⟩ : C(_, _)) := by
      apply ContinuousMap.ext; intro x; apply Subtype.ext; rfl
    have hh := congrArg (fun L => L w)
      (homologyMap_square m (inclC (Set.inter_subset_right)) (⟨eV, eV.continuous⟩)
        (⟨eUV, eUV.continuous⟩) (complIncl (Set.subset_union_right : Z ⊆ Y ∪ Z)) hsq)
    simp only [LinearMap.comp_apply] at hh
    rw [hh, hcancel]
  have hp1 : homologyMap m (inclC (Set.inter_subset_left)) w = 0 :=
    homologyMap_homeo_injective eU m (by rw [map_zero, natL, hL])
  have hp2 : homologyMap m (inclC (Set.inter_subset_right)) w = 0 :=
    homologyMap_homeo_injective eV m (by rw [map_zero, natR, hR])
  have hw0 : w = 0 := by
    apply hInj
    apply Prod.ext
    · show homologyMap m (inclC (Set.inter_subset_left)) w
        = homologyMap m (inclC (Set.inter_subset_left)) 0
      rw [hp1, map_zero]
    · show homologyMap m (inclC (Set.inter_subset_right)) w
        = homologyMap m (inclC (Set.inter_subset_right)) 0
      rw [hp2, map_zero]
  exact hu (homologyMap_homeo_injective eUV.symm m (by rw [map_zero, ← hw, hw0]))

/-- A `k`-cell parametrisation. -/
structure Cell (k : ℕ) where
  toFun : Cube k → Ω
  cont : Continuous toFun
  inj : Function.Injective toFun

/-- `Ω` minus the image of a cell. -/
abbrev Cell.compl {k : ℕ} (g : Cell k) : Type := ↥((Set.range g.toFun)ᶜ : Set Ω)

/-- The image of a cell is compact, hence closed in `Ω`. -/
theorem Cell.isClosed_range {k : ℕ} (g : Cell k) : IsClosed (Set.range g.toFun) :=
  (isCompact_range g.cont).isClosed

/-! #### Support lemmas for embedded-cell complement acyclicity -/

instance instContractibleUnitInterval : ContractibleSpace (unitInterval) :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩

instance (k : ℕ) : ContractibleSpace (Cube k) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨(0 : Cube k), ⟨?_⟩⟩
  refine
    { toFun := fun p i => ⟨(1 - (p.1 : ℝ)) * ((p.2 i : ℝ)), ?_, ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · exact mul_nonneg (by have := p.1.2.2; linarith) (p.2 i).2.1
  · exact mul_le_one₀ (by have := p.1.2.1; linarith) (p.2 i).2.1 (p.2 i).2.2
  · apply continuous_pi; intro i
    apply Continuous.subtype_mk
    exact (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
  · intro x; funext i; apply Subtype.ext
    show (1 - ((0 : unitInterval) : ℝ)) * ((x i : ℝ)) = ((x i : ℝ))
    rw [Set.Icc.coe_zero]; ring
  · intro x; funext i; apply Subtype.ext
    show (1 - ((1 : unitInterval) : ℝ)) * ((x i : ℝ)) = (((0 : Cube k) i : unitInterval) : ℝ)
    rw [Set.Icc.coe_one, show (((0 : Cube k) i : unitInterval) : ℝ) = 0 from rfl]; ring

/-! Local connectedness is a local property. This transfer lemma uses
open subsets and their concrete connected neighborhoods. -/
theorem locallyConnected_of_open_neighborhoods {X : Type*} [TopologicalSpace X]
    (hneighborhood : ∀ x : X, ∃ W : Set X,
      IsOpen W ∧ x ∈ W ∧ LocallyConnectedSpace ↥W) : LocallyConnectedSpace X := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x O hO
  obtain ⟨W, hWo, hxW, hWlc⟩ := hneighborhood x
  letI : LocallyConnectedSpace ↥W := hWlc
  let wx : W := ⟨x, hxW⟩
  have hpre : Subtype.val ⁻¹' O ∈ nhds wx :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hO
  obtain ⟨N, hNO, hNo, hxN, hNc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
      (inferInstance : LocallyConnectedSpace ↥W) wx _ hpre
  refine ⟨Subtype.val '' N, ?_, hWo.isOpenEmbedding_subtypeVal.isOpenMap N hNo,
    ⟨wx, hxN, rfl⟩, hNc.image _ continuous_subtype_val.continuousOn⟩
  rintro y ⟨wy, hwy, rfl⟩
  exact hNO hwy

theorem sphere_locallyConnected : LocallyConnectedSpace Ω := by
  apply locallyConnected_of_open_neighborhoods
  intro x
  have hpole : ∃ a : Ω, x ≠ a := by
    by_cases hx : x = northPole 2
    · exact ⟨southPole 2, by rw [hx]; exact north_ne_south 2⟩
    · exact ⟨northPole 2, hx⟩
  obtain ⟨a, hxa⟩ := hpole
  exact ⟨{a}ᶜ, isOpen_compl_singleton, hxa,
    (sphereMinusPointHomeo 2 a).locallyConnectedSpace⟩

/-- The sphere computation also provides a particular nonzero class,
rather than merely a negated contractibility proposition. -/
noncomputable def sphereTopClass : Homology 2 Ω :=
  let eSphere := (homology_sphere_recursion 1 1
    (by norm_num)).some
  let eCircle := CircleRank.circleHomologyOne.some
  (eSphere.trans eCircle).symm 1

theorem sphere_homology_two_nontrivial : Nontrivial (Homology 2 Ω) := by
  obtain ⟨eSphere⟩ :=
    homology_sphere_recursion 1 1 (by norm_num)
  obtain ⟨eCircle⟩ := CircleRank.circleHomologyOne
  let e := eSphere.trans eCircle
  refine ⟨⟨e.symm 0, e.symm 1, ?_⟩⟩
  intro h
  have he := congrArg e h
  have h01 : (0 : ℤ) = 1 := by
    simpa only [LinearEquiv.apply_symm_apply] using he
  exact zero_ne_one h01

/-- `S²` is not contractible (`H₂(S²) ≠ 0`).  Isolated leaf: this needs the circle
computation `ker (mvAntiDiagonalHomology (U 1) (V 1) 0) ≃ ℤ` completed — orthogonal
to invariance of domain.  Used only to rule out a `k`-cell filling `S²`. -/
theorem sphere_not_contractible : ¬ ContractibleSpace Ω := by
  intro hcontractible
  letI : ContractibleSpace Ω := hcontractible
  letI : Nontrivial (Homology 2 Ω) := sphere_homology_two_nontrivial
  have hss : Subsingleton (Homology 2 Ω) := contractible_homology_succ 1
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Homology 2 Ω)
  exact hxy (@Subsingleton.elim _ hss x y)

/-- `Cube k` is compact and `Ω` is Hausdorff, so an injective continuous
`Cube k → Ω` is an embedding. -/
theorem cell_isEmbedding {k : ℕ} (g : Cell k) : IsEmbedding g.toFun :=
  (Continuous.isClosedEmbedding g.cont g.inj).isEmbedding

/-- An embedded `k`-cell does not fill `S²`. -/
theorem cell_range_ne_univ {k : ℕ} (g : Cell k) : (Set.range g.toFun)ᶜ.Nonempty := by
  rw [Set.nonempty_compl]
  intro hfull
  have hcube : Cube k ≃ₜ ↥(Set.range g.toFun) := (cell_isEmbedding g).toHomeomorph
  have huniv : (↥(Set.range g.toFun) : Type) ≃ₜ Ω :=
    (Homeomorph.setCongr hfull).trans (Homeomorph.Set.univ Ω)
  exact sphere_not_contractible ((hcube.trans huniv).symm.contractibleSpace)

instance {k : ℕ} (g : Cell k) : Nonempty g.compl := by
  obtain ⟨y, hy⟩ := cell_range_ne_univ g
  exact ⟨⟨y, hy⟩⟩

/-- Package `IsAcyclic` from: nonempty, higher homology vanishes, reduced `H₀` vanishes. -/
theorem isAcyclic_of_core {X : Type*} [TopologicalSpace X] [Nonempty X]
    (hhi : ∀ m : ℕ, ∀ u : Homology (m + 1) X, u = 0)
    (hlo : ∀ u : Homology 0 X, descendedAugmentation u = 0 → u = 0) :
    IsAcyclic X := by
  refine ⟨⟨LinearEquiv.ofBijective (descendedAugmentation (X := X)) ⟨?_, ?_⟩⟩, ?_⟩
  · intro a b hab
    exact sub_eq_zero.mp (hlo (a - b) (by rw [map_sub, hab, sub_self]))
  · exact descendedAugmentation_surjective
  · intro n; exact ⟨fun a b => by rw [hhi n a, hhi n b]⟩

/-- From `IsAcyclic` and nonemptiness, `descendedAugmentation` is injective. -/
theorem IsAcyclic.aug_injective {X : Type*} [TopologicalSpace X] [Nonempty X]
    (h : IsAcyclic X) : Function.Injective (descendedAugmentation (X := X)) := by
  obtain ⟨e⟩ := h.1
  have hsurj : Function.Surjective
      ((descendedAugmentation (X := X)).comp (e.symm : ℤ →ₗ[ℤ] Homology 0 X)) :=
    descendedAugmentation_surjective.comp e.symm.surjective
  have hinj := int_surjective_endo_injective hsurj
  intro x y hxy
  apply e.injective
  apply hinj
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using hxy

namespace AcyclicCoverHomology

theorem point_augmentation {X : Type*} [TopologicalSpace X] (x : X) :
    descendedAugmentation (pointH0 x) = 1 := by
  have hmemc : Finsupp.single (pointSimplexZero x) (1 : ℤ) ∈ cycles (X := X) 0 :=
    Submodule.mem_top
  show descendedAugmentation (X := X) (Submodule.Quotient.mk
    (⟨Finsupp.single (pointSimplexZero x) 1, hmemc⟩ : ↥(cycles (X := X) 0))) = 1
  rw [descendedAugmentation_mk, augmentation_single]

/-- Split ordinary H₀ into reduced H₀ and the coefficient of a chosen point. -/
noncomputable def splitZero {X : Type*} [TopologicalSpace X] (x : X) :
    Homology 0 X ≃ₗ[ℤ] (reducedZero X × ℤ) where
  toFun z := (⟨z - descendedAugmentation z • pointH0 x, by
    change descendedAugmentation (z - descendedAugmentation z • pointH0 x) = 0
    rw [map_sub, map_smul, point_augmentation, smul_eq_mul, mul_one, sub_self]⟩,
    descendedAugmentation z)
  invFun z := z.1.val + z.2 • pointH0 x
  left_inv z := sub_add_cancel _ _
  right_inv z := by
    obtain ⟨u, a⟩ := z
    have hu : descendedAugmentation u.val = 0 := u.property
    apply Prod.ext
    · apply Subtype.ext
      simp [map_add, map_smul, hu, point_augmentation]
    · simp [map_add, map_smul, hu, point_augmentation]
  map_add' z w := by
    apply Prod.ext
    · apply Subtype.ext
      show z + w - descendedAugmentation (z + w) • pointH0 x =
        (z - descendedAugmentation z • pointH0 x) + (w - descendedAugmentation w • pointH0 x)
      simp only [map_add, add_smul]
      abel
    · exact map_add _ _ _
  map_smul' a z := by
    apply Prod.ext
    · apply Subtype.ext
      show a • z - descendedAugmentation (a • z) • pointH0 x =
        a • (z - descendedAugmentation z • pointH0 x)
      simp only [map_smul, smul_sub, smul_smul, smul_eq_mul]
    · exact map_smul _ _ _

theorem nonempty_of_reduced_equiv {X : Type*} [TopologicalSpace X]
    (e : reducedZero X ≃ₗ[ℤ] ℤ) : Nonempty X := by
  classical
  by_contra hn
  letI : IsEmpty X := not_nonempty_iff.mp hn
  letI : IsEmpty (SingularSimplex 0 X) := ⟨fun σ => isEmptyElim (simplexZeroPoint σ)⟩
  letI : Subsingleton (SingularChain 0 X) := inferInstance
  letI : Subsingleton (Homology 0 X) := inferInstance
  have heq : e.symm 0 = e.symm 1 := Subsingleton.elim _ _
  have h01 := congrArg e heq
  simp only [LinearEquiv.apply_symm_apply] at h01
  exact zero_ne_one h01

noncomputable def ordinaryZeroEquiv {X : Type*} [TopologicalSpace X]
    (e : reducedZero X ≃ₗ[ℤ] ℤ) : Homology 0 X ≃ₗ[ℤ] (ℤ × ℤ) :=
  let x := (nonempty_of_reduced_equiv e).some
  (splitZero x).trans (e.prodCongr (LinearEquiv.refl ℤ ℤ))

theorem kernel_eq_reduced {X : Type} [TopologicalSpace X]
    (U V : Set X) (hUV : SmallChainsComputeHomology (pairCover U V))
    [Nonempty ↥U] [Nonempty ↥V] (hU : IsAcyclic ↥U) (hV : IsAcyclic ↥V) :
    LinearMap.ker (ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV 0)) =
      reducedZero ↥(U ∩ V) := by
  ext z
  change ordinaryMayerVietorisAntiDiagonalOfEquivs (natWindow U V hUV 0) z = 0 ↔
    descendedAugmentation z = 0
  rw [ordinaryMayerVietorisAntiDiagonalOfEquivs_natWindow]
  constructor
  · intro hz
    have hzU : homologyMap 0 (inclC (Set.inter_subset_left : U ∩ V ⊆ U)) z = 0 :=
      congrArg Prod.fst hz
    have ha := congrArg (descendedAugmentation (X := ↥U)) hzU
    simpa only [descendedAugmentation_homologyMap, map_zero] using ha
  · intro ha
    show (homologyMap 0 (inclC (Set.inter_subset_left : U ∩ V ⊆ U)) z,
        -(homologyMap 0 (inclC (Set.inter_subset_right : U ∩ V ⊆ V)) z)) = (0, 0)
    apply Prod.ext
    · apply hU.aug_injective
      rw [descendedAugmentation_homologyMap, ha, map_zero]
    · have hv : homologyMap 0 (inclC (Set.inter_subset_right : U ∩ V ⊆ V)) z = 0 := by
        apply hV.aug_injective
        rw [descendedAugmentation_homologyMap, ha, map_zero]
      simp [hv]

/-- The connecting map of an acyclic open cover identifies H₁ of the
ambient space with reduced H₀ of the intersection. -/
noncomputable def connectingEquiv {X : Type} [TopologicalSpace X]
    (U V : Set X) (hUo : IsOpen U) (hVo : IsOpen V) (hcover : U ∪ V = Set.univ)
    [Nonempty ↥U] [Nonempty ↥V] (hU : IsAcyclic ↥U) (hV : IsAcyclic ↥V) :
    Homology 1 X ≃ₗ[ℤ] reducedZero ↥(U ∩ V) := by
  obtain ⟨hopen, hcov⟩ := pairCover_isOpenCover
    hUo hVo hcover.ge
  have hUV := smallChainsComputeHomology_holds
    (pairCover U V) hopen hcov
  let window : OrdinaryMayerVietorisTwoDegreeEquivs U V 0 :=
    ⟨natWindow U V hUV 0, natWindow U V hUV 1⟩
  letI : Subsingleton (Homology 1 ↥U) := hU.2 0
  letI : Subsingleton (Homology 1 ↥V) := hV.2 0
  have hsum : LinearMap.range (ordinaryMayerVietorisSumOfEquivs window.succ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro z ⟨x, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
  have hi : Function.Injective (ordinaryMayerVietorisConnectingOfEquivs window) := by
    apply LinearMap.ker_eq_bot.mp
    rw [ordinaryMayerVietoris_exact_at_small_of_equivs window, hsum]
  have hr : LinearMap.range (ordinaryMayerVietorisConnectingOfEquivs window) =
      reducedZero ↥(U ∩ V) :=
    (ordinaryMayerVietoris_exact_at_inter_of_equivs window).symm.trans (kernel_eq_reduced U V hUV hU hV)
  exact (LinearEquiv.ofInjective _ hi).trans (LinearEquiv.ofEq _ _ hr)

end AcyclicCoverHomology

/-- The cube reindexing `Cube k × I ≃ₜ Cube (k+1)`. -/
noncomputable def cubeSucc (k : ℕ) : Cube k × unitInterval ≃ₜ Cube (k + 1) where
  toFun p := Fin.snoc p.1 p.2
  invFun q := (Fin.init q, q (Fin.last k))
  left_inv p := by
    ext i
    · simp [Fin.init, Fin.snoc_castSucc]
    · simp [Fin.snoc_last]
  right_inv q := by
    ext i
    exact Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc, Fin.init]) i
  continuous_toFun := by
    refine continuous_pi (fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact continuous_snd
    · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    Continuous.prodMk
      (continuous_pi (fun i => (continuous_apply _).comp continuous_id))
      (continuous_apply _)

namespace BisectionIntervals

/-- The recursion carries just an interval and proof fields. In particular,
no homology class with an interval-dependent type occurs in its data. -/
structure State (P : ℝ → ℝ → Prop) where
  lower : ℝ
  upper : ℝ
  lower_nonneg : 0 ≤ lower
  upper_le_one : upper ≤ 1
  ordered : lower ≤ upper
  survives : P lower upper

def Refines {P : ℝ → ℝ → Prop} (s t : State P) : Prop :=
  s.lower ≤ t.lower ∧ t.upper ≤ s.upper ∧
    t.upper - t.lower = (s.upper - s.lower) / 2

/-- This theorem is the opaque boundary around the entire recursion. Its
consumers receive scalar sequences and equations, never a recursive term
whose projections contain quotient-valued data. -/
theorem exists_intervals (P : ℝ → ℝ → Prop) (hbase : P 0 1)
    (hstep : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → P a b →
      ∃ a' b', 0 ≤ a' ∧ b' ≤ 1 ∧ a' ≤ b' ∧ P a' b' ∧
        a ≤ a' ∧ b' ≤ b ∧ b' - a' = (b - a) / 2) :
    ∃ A B : ℕ → ℝ, A 0 = 0 ∧ B 0 = 1 ∧
      (∀ j, 0 ≤ A j) ∧ (∀ j, B j ≤ 1) ∧ (∀ j, A j ≤ B j) ∧
      (∀ j, P (A j) (B j)) ∧
      (∀ j, A j ≤ A (j + 1) ∧ B (j + 1) ≤ B j) ∧
      (∀ j, B j - A j = (1 / 2 : ℝ)^j) := by
  classical
  have hex : ∀ s : State P, ∃ t : State P, Refines s t := by
    intro s
    obtain ⟨a, b, ha, hb, hab, hp, hsa, hbs, hw⟩ :=
      hstep s.lower s.upper s.lower_nonneg s.upper_le_one s.ordered s.survives
    exact ⟨⟨a, b, ha, hb, hab, hp⟩, hsa, hbs, hw⟩
  let next : State P → State P := fun s => Classical.choose (hex s)
  have hnext : ∀ s, Refines s (next s) := fun s => Classical.choose_spec (hex s)
  let initial : State P := ⟨0, 1, le_rfl, le_rfl, zero_le_one, hbase⟩
  let states : ℕ → State P := fun j => Nat.rec initial (fun _ s => next s) j
  have hs0 : states 0 = initial := rfl
  have hsucc : ∀ j, states (j + 1) = next (states j) := fun j => rfl
  have hnest : ∀ j, (states j).lower ≤ (states (j + 1)).lower ∧
      (states (j + 1)).upper ≤ (states j).upper := by
    intro j
    rw [hsucc]
    exact ⟨(hnext (states j)).1, (hnext (states j)).2.1⟩
  have hwidth : ∀ j, (states j).upper - (states j).lower = (1 / 2 : ℝ)^j := by
    intro j
    induction j with
    | zero => simp [hs0, initial]
    | succ j ih =>
        have hw := (hnext (states j)).2.2
        rw [← hsucc j] at hw
        rw [hw, ih, pow_succ]
        ring
  refine ⟨fun j => (states j).lower, fun j => (states j).upper,
    rfl, rfl, ?_, ?_, ?_, ?_, hnest, hwidth⟩
  · exact fun j => (states j).lower_nonneg
  · exact fun j => (states j).upper_le_one
  · exact fun j => (states j).ordered
  · exact fun j => (states j).survives

theorem lower_monotone {A B : ℕ → ℝ}
    (hnest : ∀ j, A j ≤ A (j + 1) ∧ B (j + 1) ≤ B j) : Monotone A :=
  monotone_nat_of_le_succ (fun j => (hnest j).1)

theorem upper_antitone {A B : ℕ → ℝ}
    (hnest : ∀ j, A j ≤ A (j + 1) ∧ B (j + 1) ≤ B j) : Antitone B :=
  antitone_nat_of_succ_le (fun j => (hnest j).2)

/-- All scalar bisection trajectories converge to the same lower/upper
endpoint. This proof is independent of the homology predicate P. -/
theorem common_limit {A B : ℕ → ℝ}
    (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, B j ≤ 1)
    (hAB : ∀ j, A j ≤ B j)
    (hnest : ∀ j, A j ≤ A (j + 1) ∧ B (j + 1) ≤ B j)
    (hwidth : ∀ j, B j - A j = (1 / 2 : ℝ)^j) :
    ∃ L : unitInterval, Filter.Tendsto A Filter.atTop (nhds L.val) ∧
      Filter.Tendsto B Filter.atTop (nhds L.val) := by
  have hmono := lower_monotone hnest
  have hbound : ∀ j, A j ≤ 1 := fun j => (hAB j).trans (hB j)
  have hAbdd : BddAbove (Set.range A) :=
    ⟨1, by rintro x ⟨j, rfl⟩; exact hbound j⟩
  have hlimA := tendsto_atTop_ciSup hmono hAbdd
  have hlimWidth : Filter.Tendsto (fun j => B j - A j) Filter.atTop (nhds 0) := by
    simp only [hwidth]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimB : Filter.Tendsto B Filter.atTop (nhds (⨆ j, A j)) := by
    have h := hlimWidth.add hlimA
    simpa only [sub_add_cancel, zero_add] using h
  refine ⟨⟨⨆ j, A j, ?_⟩, hlimA, hlimB⟩
  exact ⟨ge_of_tendsto hlimA (Filter.Eventually.of_forall hA),
    le_of_tendsto hlimA (Filter.Eventually.of_forall hbound)⟩

end BisectionIntervals

set_option maxHeartbeats 4000000 in
/-- **Strickland Thm 21.7.**  The complement of an embedded `k`-cell in `Ω = S²`
is acyclic. -/
theorem embeddedCellComplementAcyclic : ∀ (k : ℕ) (g : Cell k), IsAcyclic g.compl := by
  intro k
  induction k with
  | zero =>
    intro g
    have hconst : ∀ x y : Cube 0, x = y := fun x y => funext (fun i => i.elim0)
    obtain ⟨c0⟩ : Nonempty (Cube 0) := ⟨fun i => i.elim0⟩
    have hrange : Set.range g.toFun = {g.toFun c0} := by
      apply Set.Subset.antisymm
      · rintro _ ⟨x, rfl⟩; rw [Set.mem_singleton_iff, hconst x c0]
      · rintro _ rfl; exact ⟨c0, rfl⟩
    have hac : IsAcyclic ↥(({g.toFun c0}ᶜ) : Set Ω) := by
      haveI : ContractibleSpace ↥(({g.toFun c0}ᶜ) : Set Ω) :=
        sphereMinusPoint_contractible 2 (g.toFun c0)
      exact isAcyclic_of_contractible _
    exact IsAcyclic.congr
      (Homeomorph.setCongr (congrArg (·ᶜ) hrange.symm)) hac
  | succ k ih =>
    intro g
    haveI : Nonempty g.compl := inferInstance
    -- reindex domain
    set φ : Cube k × unitInterval ≃ₜ Cube (k + 1) := cubeSucc k with hφ
    set G : Cube k × unitInterval → Ω := g.toFun ∘ φ with hG
    have hGc : Continuous G := g.cont.comp φ.continuous
    have hGi : Function.Injective G := g.inj.comp φ.injective
    have hGrange : Set.range G = Set.range g.toFun := by
      rw [hG, Set.range_comp, φ.surjective.range_eq, Set.image_univ]
    -- slabs
    set slab : ℝ → ℝ → Set Ω := fun a b =>
      G '' (Set.univ ×ˢ {s : unitInterval | a ≤ (s : ℝ) ∧ (s : ℝ) ≤ b}) with hslab
    have slab_compact : ∀ a b, IsCompact (slab a b) := by
      intro a b
      refine (IsCompact.image ?_ hGc)
      exact (isCompact_univ.prod (isClosed_le continuous_const continuous_subtype_val
        |>.inter (isClosed_le continuous_subtype_val continuous_const)).isCompact)
    have slab_closed : ∀ a b, IsClosed (slab a b) := fun a b => (slab_compact a b).isClosed
    have slab_union : ∀ a c b, a ≤ c → c ≤ b →
        slab a c ∪ slab c b = slab a b := by
      intro a c b hac hcb
      rw [hslab, ← Set.image_union, ← Set.prod_union]
      congr 2
      ext s
      simp only [Set.mem_union, Set.mem_setOf_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hcb⟩
        · exact ⟨hac.trans h1, h2⟩
      · rintro ⟨h1, h2⟩
        rcases le_total (s : ℝ) c with h | h
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨h, h2⟩
    have slab_inter : ∀ a c b, a ≤ c → c ≤ b →
        slab a c ∩ slab c b = G '' (Set.univ ×ˢ {s : unitInterval | (s : ℝ) = c}) := by
      intro a c b hac hcb
      apply Set.Subset.antisymm
      · rintro y ⟨⟨p, ⟨-, hp2⟩, rfl⟩, ⟨q, ⟨-, hq2⟩, hq⟩⟩
        have hpq : p = q := hGi hq.symm
        subst hpq
        exact ⟨p, ⟨Set.mem_univ _, le_antisymm hp2.2 hq2.1⟩, rfl⟩
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        exact ⟨⟨p, ⟨Set.mem_univ _, ⟨hp ▸ hac, le_of_eq hp⟩⟩, rfl⟩,
          ⟨p, ⟨Set.mem_univ _, ⟨le_of_eq hp.symm, hp ▸ hcb⟩⟩, rfl⟩⟩
    -- the limit `k`-cell at a level `c`
    have limCont : ∀ c : unitInterval, Continuous (fun x : Cube k => G (x, c)) :=
      fun c => hGc.comp (Continuous.prodMk continuous_id continuous_const)
    have limInj : ∀ c : unitInterval, Function.Injective (fun x : Cube k => G (x, c)) :=
      fun c x x' h => (Prod.ext_iff.mp (hGi h)).1
    set limCell : unitInterval → Cell k := fun c =>
      ⟨fun x => G (x, c), limCont c, limInj c⟩ with hlimCell
    have limRange : ∀ c : unitInterval,
        Set.range (limCell c).toFun = G '' (Set.univ ×ˢ {s : unitInterval | (s : ℝ) = (c : ℝ)}) := by
      intro c
      apply Set.Subset.antisymm
      · rintro _ ⟨x, rfl⟩; exact ⟨(x, c), ⟨Set.mem_univ _, rfl⟩, rfl⟩
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        refine ⟨p.1, ?_⟩
        have hpp : (p.1, c) = p := Prod.ext rfl (Subtype.ext hp).symm
        show G (p.1, c) = G p
        rw [hpp]
    -- generic bisection: from a nonzero class, derive `False`, given it dies at each level.
    -- `slab a b` always lies in `slab 0 1 = range G = range g`.
    have hrangeEq : slab 0 1 = Set.range g.toFun := by
      rw [hslab, ← hGrange]
      apply Set.Subset.antisymm
      · rintro _ ⟨p, -, rfl⟩; exact ⟨p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        exact ⟨p, ⟨Set.mem_univ _, ⟨p.2.2.1, p.2.2.2⟩⟩, rfl⟩
    have slab_le : ∀ a b, slab a b ⊆ slab 0 1 := by
      rintro a b _ ⟨p, -, rfl⟩
      exact ⟨p, ⟨Set.mem_univ _, ⟨p.2.2.1, p.2.2.2⟩⟩, rfl⟩
    have slabSub : ∀ a b, ((slab 0 1)ᶜ : Set Ω) ⊆ ((slab a b)ᶜ) := fun a b =>
      Set.compl_subset_compl.mpr (slab_le a b)
    have slab_nest : ∀ a b a' b', a ≤ a' → b' ≤ b → slab a' b' ⊆ slab a b := by
      rintro a b a' b' hla hlb _ ⟨p, hpm, rfl⟩
      exact ⟨p, ⟨Set.mem_univ _, ⟨le_trans hla hpm.2.1, le_trans hpm.2.2 hlb⟩⟩, rfl⟩
    have hcompl_eq : ((slab 0 1)ᶜ : Set Ω) = (Set.range g.toFun)ᶜ := by rw [hrangeEq]
    haveI : Nonempty ↥((slab 0 1)ᶜ : Set Ω) := hcompl_eq ▸ (inferInstance : Nonempty g.compl)
    -- acyclic intersection at a midpoint
    have interAcyclic : ∀ a b : ℝ, a ≤ b → 0 ≤ a → b ≤ 1 →
        IsAcyclic ↥(((slab a ((a + b) / 2)) ∩ (slab ((a + b) / 2) b))ᶜ : Set Ω) := by
      intro a b hab h0a hb1
      have hac : a ≤ (a + b) / 2 := by linarith
      have hcb : (a + b) / 2 ≤ b := by linarith
      have hc0 : (0:ℝ) ≤ (a + b) / 2 := le_trans h0a hac
      have hc1 : (a + b) / 2 ≤ 1 := le_trans hcb hb1
      have heq : (slab a ((a + b) / 2) ∩ slab ((a + b) / 2) b)
          = Set.range (limCell ⟨(a + b) / 2, ⟨hc0, hc1⟩⟩).toFun := by
        rw [slab_inter a ((a + b) / 2) b hac hcb, limRange ⟨(a + b) / 2, ⟨hc0, hc1⟩⟩]
      exact IsAcyclic.congr (Homeomorph.setCongr (congrArg (·ᶜ) heq.symm))
        (ih (limCell ⟨(a + b) / 2, ⟨hc0, hc1⟩⟩))
    -- bisection step (data-valued).  `have`, not `let`: keep it opaque to `whnf`
    -- so downstream projections do not force its `Classical.byCases`/`mvSplit` body.
    have step : ∀ (dm : ℕ) (a b : ℝ), 0 ≤ a → b ≤ 1 → a ≤ b →
        ∀ (u : Homology dm ↥((slab a b)ᶜ : Set Ω)), u ≠ 0 →
        Σ' (a' : ℝ) (b' : ℝ) (u' : Homology dm ↥((slab a' b')ᶜ : Set Ω)),
          (u' ≠ 0) ×'
          (∀ hs : ((slab a b)ᶜ : Set Ω) ⊆ ((slab a' b')ᶜ),
            u' = homologyMap dm (inclC hs) u) ×'
          (0 ≤ a') ×' (b' ≤ 1) ×' (a' ≤ b') ×'
          (a ≤ a') ×' (b' ≤ b) ×' (b' - a' = (b - a) / 2) :=
      fun dm a b h0a hb1 hab u hune => by
        have hac : a ≤ (a + b) / 2 := by linarith
        have hcb : (a + b) / 2 ≤ b := by linarith
        have hc0 : (0:ℝ) ≤ (a + b) / 2 := le_trans h0a hac
        have hc1 : (a + b) / 2 ≤ 1 := le_trans hcb hb1
        set c := (a + b) / 2 with hcdef
        have hUn : slab a c ∪ slab c b = slab a b := slab_union a c b hac hcb
        set eqh : ↥((slab a c ∪ slab c b)ᶜ : Set Ω) ≃ₜ ↥((slab a b)ᶜ : Set Ω) :=
          Homeomorph.setCongr (congrArg (·ᶜ) hUn) with heqh
        set u' : Homology dm ↥((slab a c ∪ slab c b)ᶜ : Set Ω) :=
          homologyMap dm (⟨eqh.symm, eqh.symm.continuous⟩ : C(_, _)) u with hu'
        have hu'ne : u' ≠ 0 := fun h =>
          hune (homologyMap_homeo_injective eqh.symm dm (by rw [← hu', h, map_zero]))
        have hInter := interAcyclic a b hab h0a hb1
        have hsplit := mvSplit (slab_closed a c) (slab_closed c b) hInter dm u' hu'ne
        have hcast : ∀ (a₂ b₂ : ℝ) (hs : ((slab a b)ᶜ : Set Ω) ⊆ ((slab a₂ b₂)ᶜ))
            (ci : C(↥((slab a c ∪ slab c b)ᶜ : Set Ω), ↥((slab a₂ b₂)ᶜ : Set Ω)))
            (_ : ∀ x, ((ci x : ↥((slab a₂ b₂)ᶜ : Set Ω)) : Ω)
              = ((x : ↥((slab a c ∪ slab c b)ᶜ : Set Ω)) : Ω)),
            homologyMap dm ci u' = homologyMap dm (inclC hs) u := by
          intro a₂ b₂ hs ci hci
          have hmapeq : ci.comp (⟨eqh.symm, eqh.symm.continuous⟩ : C(_, _)) = inclC hs := by
            apply ContinuousMap.ext; intro x; apply Subtype.ext
            rw [ContinuousMap.comp_apply, hci]; rfl
          rw [hu', ← LinearMap.comp_apply, ← homologyMap_comp, hmapeq]
        by_cases hL : homologyMap dm
            (complIncl (Set.subset_union_left : slab a c ⊆ slab a c ∪ slab c b)) u' = 0
        · have hRnz : homologyMap dm
              (complIncl (Set.subset_union_right : slab c b ⊆ slab a c ∪ slab c b)) u' ≠ 0 :=
            (hsplit.resolve_left (not_not.mpr hL))
          exact ⟨c, b,
            homologyMap dm
              (complIncl (Set.subset_union_right : slab c b ⊆ slab a c ∪ slab c b)) u',
            hRnz,
            (fun hs => hcast c b hs
              (complIncl (Set.subset_union_right : slab c b ⊆ slab a c ∪ slab c b))
              (fun _ => rfl)),
            hc0, hb1, hcb, hac, le_refl b, by rw [hcdef]; ring⟩
        · exact ⟨a, c,
            homologyMap dm
              (complIncl (Set.subset_union_left : slab a c ⊆ slab a c ∪ slab c b)) u',
            hL,
            (fun hs => hcast a c hs
              (complIncl (Set.subset_union_left : slab a c ⊆ slab a c ∪ slab c b))
              (fun _ => rfl)),
            h0a, hc1, hac, le_refl a, hcb, by rw [hcdef]; ring⟩
    -- the bisection contradiction.  Freeze `slab`, `G`, `φ`, `limCell` as opaque
    -- locals: their definitional unfolding inside the deeply-nested recursion below
    -- makes `whnf` diverge.  All facts we need about them are already `have`s above.
    clear_value limCell slab G φ
    have bisect : ∀ (dm : ℕ) (u₀ : Homology dm ↥((slab 0 1)ᶜ : Set Ω)),
        u₀ ≠ 0 →
        (∀ (c : unitInterval)
            (hsu : ((slab 0 1)ᶜ : Set Ω) ⊆ (Set.range (limCell c).toFun)ᶜ),
          homologyMap dm (inclC hsu) u₀ = 0) → False := by
      intro dm u₀ hu₀ hdieAt
      classical
      let survives (a b : ℝ) : Prop :=
        homologyMap dm (inclC (slabSub a b)) u₀ ≠ 0
      have hstart : survives 0 1 := by
        have hid : inclC (slabSub 0 1) = ContinuousMap.id _ := by
          apply ContinuousMap.ext
          intro x
          rfl
        change homologyMap dm (inclC (slabSub 0 1)) u₀ ≠ 0
        simpa only [hid, homologyMap_id, LinearMap.id_apply] using hu₀
      have scalarStep : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → survives a b →
          ∃ a' b', 0 ≤ a' ∧ b' ≤ 1 ∧ a' ≤ b' ∧ survives a' b' ∧
            a ≤ a' ∧ b' ≤ b ∧ b' - a' = (b - a) / 2 := by
        intro a b h0a hb1 hab hu
        obtain ⟨a', b', u', hune, hlink, h0a', hb1', hab', hnestA, hnestB, hwidth⟩ :=
          step dm a b h0a hb1 hab (homologyMap dm (inclC (slabSub a b)) u₀) hu
        have hs : ((slab a b)ᶜ : Set Ω) ⊆ (slab a' b')ᶜ :=
          Set.compl_subset_compl.mpr (slab_nest a b a' b' hnestA hnestB)
        have hu' : u' = homologyMap dm (inclC (slabSub a' b')) u₀ := by
          rw [hlink hs, ← LinearMap.comp_apply, ← homologyMap_comp, inclC_comp_inclC]
        refine ⟨a', b', h0a', hb1', hab', ?_, hnestA, hnestB, hwidth⟩
        change homologyMap dm (inclC (slabSub a' b')) u₀ ≠ 0
        rwa [hu'] at hune
      obtain ⟨A, B, hA0, hB0, h0A, hB1, hAB, hsurvives, hnest, hwid⟩ :=
        BisectionIntervals.exists_intervals survives hstart scalarStep
      have hUdat : ∀ j, ∃ (u : Homology dm ↥((slab (A j) (B j))ᶜ : Set Ω)), u ≠ 0 ∧
          u = homologyMap dm (inclC (slabSub (A j) (B j))) u₀ := fun j =>
        ⟨homologyMap dm (inclC (slabSub (A j) (B j))) u₀, hsurvives j, rfl⟩
      -- convergence
      have hAmono : Monotone A := monotone_nat_of_le_succ (fun j => (hnest j).1)
      have hBanti : Antitone B := antitone_nat_of_succ_le (fun j => (hnest j).2)
      have hAle1 : ∀ j, A j ≤ 1 := fun j => le_trans (hAB j) (hB1 j)
      obtain ⟨L, hLtenA⟩ : ∃ L, Filter.Tendsto A Filter.atTop (nhds L) :=
        ⟨_, tendsto_atTop_ciSup hAmono ⟨1, fun _ ⟨j, hj⟩ => hj ▸ hAle1 j⟩⟩
      have hLtenB : Filter.Tendsto B Filter.atTop (nhds L) := by
        have hd : Filter.Tendsto (fun j => B j - A j) Filter.atTop (nhds 0) := by
          simp only [hwid]
          exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have hbb := hd.add hLtenA
        simpa using hbb
      have hLmem : L ∈ unitInterval := by
        refine ⟨ge_of_tendsto hLtenA (Filter.Eventually.of_forall h0A),
          le_of_tendsto hLtenA (Filter.Eventually.of_forall hAle1)⟩
      set cInf : unitInterval := ⟨L, hLmem⟩ with hcInf
      have hKinter : (⋂ j, {s : unitInterval | A j ≤ (s:ℝ) ∧ (s:ℝ) ≤ B j})
          = {s : unitInterval | (s:ℝ) = L} := by
        ext s
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        constructor
        · intro h
          exact le_antisymm
            (ge_of_tendsto hLtenB (Filter.Eventually.of_forall (fun j => (h j).2)))
            (le_of_tendsto hLtenA (Filter.Eventually.of_forall (fun j => (h j).1)))
        · intro h j
          exact ⟨h ▸ hAmono.ge_of_tendsto hLtenA j, h ▸ hBanti.le_of_tendsto hLtenB j⟩
      have hSlabInter : (⋂ j, slab (A j) (B j)) = Set.range (limCell cInf).toFun := by
        have hcov : (⋂ j, slab (A j) (B j))
            = G '' (⋂ j, Set.univ ×ˢ {s : unitInterval | A j ≤ (s:ℝ) ∧ (s:ℝ) ≤ B j}) := by
          rw [Set.InjOn.image_iInter_eq (Function.Injective.injOn hGi)]
          exact Set.iInter_congr (fun j => by rw [hslab])
        rw [hcov, ← Set.prod_iInter, hKinter, limRange cInf]
      set U : ℕ → Set Ω := fun j => (slab (A j) (B j))ᶜ with hU
      have hUmono : Monotone U := fun i j hij => Set.compl_subset_compl.mpr
        (slab_nest (A i) (B i) (A j) (B j) (hAmono hij) (hBanti hij))
      have hUopen : ∀ j, IsOpen (U j) := fun j => (slab_closed (A j) (B j)).isOpen_compl
      have hUunion : (⋃ j, U j) = (Set.range (limCell cInf).toFun)ᶜ := by
        rw [hU]; simp only [← Set.compl_iInter]; rw [hSlabInter]
      have hlimAc : IsAcyclic ↥((Set.range (limCell cInf).toFun)ᶜ : Set Ω) := ih (limCell cInf)
      haveI : Nonempty ↥((Set.range (limCell cInf).toFun)ᶜ : Set Ω) := by
        obtain ⟨y, hy⟩ := cell_range_ne_univ (limCell cInf); exact ⟨⟨y, hy⟩⟩
      -- Initial-stage transport is explicit; no definitional unfolding
      -- of a recursive sequence is used to identify the chain-group types.
      have hU0 : U 0 = (slab 0 1)ᶜ := by simp only [hU, hA0, hB0]
      have hbaseU : ((slab 0 1)ᶜ : Set Ω) ⊆ U 0 := hU0.ge
      let initialClass : Homology dm ↥(U 0) := homologyMap dm (inclC hbaseU) u₀
      have hu0link : ∀ (hs : U 0 ⊆ (Set.range (limCell cInf).toFun)ᶜ),
          homologyMap dm (inclC hs) initialClass = 0 := by
        intro hs
        dsimp only [initialClass]
        rw [← LinearMap.comp_apply, ← homologyMap_comp, inclC_comp_inclC]
        exact hdieAt cInf (hbaseU.trans hs)
      obtain ⟨cc, hcc⟩ := Submodule.Quotient.mk_surjective _ initialClass
      obtain ⟨c₀, hc₀⟩ := cc
      have hcls : (homologyClass dm c₀ hc₀ : Homology dm ↥(U 0)) = initialClass := hcc
      have hsu : U 0 ⊆ (Set.range (limCell cInf).toFun)ᶜ := by
        rw [← hUunion]
        exact Set.subset_iUnion U 0
      have hz : homologyMap dm (inclC (Set.subset_iUnion U 0))
          (homologyClass dm c₀ hc₀) = 0 := by
        rw [hcls]
        let ec := Homeomorph.setCongr hUunion
        have hcomp : (⟨ec, ec.continuous⟩ : C(↥(⋃ j, U j), _)).comp
            (inclC (Set.subset_iUnion U 0)) = inclC hsu := by
          apply ContinuousMap.ext
          intro x
          apply Subtype.ext
          rfl
        apply homologyMap_homeo_injective ec dm
        rw [map_zero, ← LinearMap.comp_apply, ← homologyMap_comp, hcomp, hu0link hsu]
      obtain ⟨j, hj⟩ := homology_image_zero_stage U hUmono hUopen dm c₀ hc₀ hz
      obtain ⟨u, hune, hueq⟩ := hUdat j
      apply hune
      have hbridge : homologyMap dm (inclC (hUmono (Nat.zero_le j)))
          (homologyClass dm c₀ hc₀) =
          homologyMap dm (inclC (slabSub (A j) (B j))) u₀ := by
        rw [hcls]
        dsimp only [initialClass]
        rw [← LinearMap.comp_apply, ← homologyMap_comp, inclC_comp_inclC]
      rw [hueq, ← hbridge, hj]
    have hac : IsAcyclic ↥((slab 0 1)ᶜ : Set Ω) := by
      have limNe : ∀ c : unitInterval,
          Nonempty ↥((Set.range (limCell c).toFun)ᶜ : Set Ω) := fun c => by
        obtain ⟨y, hy⟩ := cell_range_ne_univ (limCell c); exact ⟨⟨y, hy⟩⟩
      refine isAcyclic_of_core (fun dm u => ?_) (fun u hu => ?_)
      · by_contra hune
        refine bisect (dm + 1) u hune (fun c hsu => ?_)
        haveI := limNe c
        letI : Subsingleton (Homology (dm + 1) ↥((Set.range (limCell c).toFun)ᶜ : Set Ω)) :=
          (ih (limCell c)).2 dm
        exact Subsingleton.elim (α := Homology (dm + 1) _) _ 0
      · by_contra hune
        refine bisect 0 u hune (fun c hsu => ?_)
        haveI := limNe c
        apply (ih (limCell c)).aug_injective
        rw [map_zero, descendedAugmentation_homologyMap]
        exact hu
    exact IsAcyclic.congr (Homeomorph.setCongr hcompl_eq) hac
/-- **Leaf.**  `H₁(S¹) ≅ ℤ`.  The file provides `Homology 1 ↥(Sph 1) ≃ ker (mvAntiDiag …)`;
finishing `ker (mvAntiDiag) ≅ ℤ` is a short exact-sequence chase orthogonal to invariance
of domain.  Consumed only by `sphereEmbeddedCircleComplementHomology` and `sphere_not_contractible`. -/
theorem circle_H1_equiv_Z : Nonempty (Homology 1 ↥(Sph 1) ≃ₗ[ℤ] ℤ) := by
  exact CircleRank.circleHomologyOne

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- `Ω ∖ {N,S}` has the homology of `S¹`. -/
theorem twoPunct_homology (a b : Ω) (hab : a ≠ b) (k : ℕ) :
    Nonempty (Homology k ↥(({a, b}ᶜ) : Set Ω) ≃ₗ[ℤ] Homology k ↥(Sph 1)) := by
  classical
  -- Step 1 : stereographic projection from `a` gives `Ω ∖ {a} ≃ₜ ES 2`.
  set eA : ↥(({a}ᶜ) : Set Ω) ≃ₜ ES 2 := sphereMinusPointHomeo 2 a with heA
  have hba : b ≠ a := fun h => hab h.symm
  set b₁ : ↥(({a}ᶜ) : Set Ω) := ⟨b, by simpa using hba⟩ with hb1
  -- Step 2 : regroup `{a,b}ᶜ` as `(Ω ∖ {a}) ∖ {b₁}` and push along `eA`.
  set e12 : ↥(({a, b}ᶜ) : Set Ω) ≃ₜ ↥(({b₁}ᶜ) : Set ↥(({a}ᶜ) : Set Ω)) :=
    { toFun := fun x => ⟨⟨(x : Ω), fun h => x.2 (Or.inl h)⟩, fun h =>
        x.2 (Or.inr (congrArg Subtype.val h))⟩
      invFun := fun y => ⟨((y : ↥(({a}ᶜ) : Set Ω)) : Ω), by
        rintro (h | h)
        · exact (y : ↥(({a}ᶜ) : Set Ω)).2 h
        · exact y.2 (Subtype.ext h)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact Continuous.subtype_mk continuous_subtype_val _
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_subtype_val.comp continuous_subtype_val } with he12
  set q : ES 2 := eA b₁ with hq
  set e23 : ↥(({b₁}ᶜ) : Set ↥(({a}ᶜ) : Set Ω)) ≃ₜ ↥(({q}ᶜ) : Set (ES 2)) :=
    eA.subtype (p := fun z => z ∈ ({b₁}ᶜ : Set _)) (q := fun w => w ∈ ({q}ᶜ : Set (ES 2)))
      (fun z => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, hq, eA.injective.eq_iff]) with he23
  -- Step 3 : translate `q` to the origin.
  set e34 : ↥(({q}ᶜ) : Set (ES 2)) ≃ₜ ↥(({(0 : ES 2)}ᶜ) : Set (ES 2)) :=
    (Homeomorph.subRight q).subtype
      (p := fun z => z ∈ ({q}ᶜ : Set (ES 2)))
      (q := fun w => w ∈ ({(0 : ES 2)}ᶜ : Set (ES 2)))
      (fun z => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Homeomorph.coe_subRight,
          sub_eq_zero]) with he34
  set eTot : ↥(({a, b}ᶜ) : Set Ω) ≃ₜ ↥(({(0 : ES 2)}ᶜ) : Set (ES 2)) :=
    (e12.trans e23).trans e34 with heTot
  -- Step 4 : radial deformation retraction `ES 2 ∖ {0} ≃ₕ Sph 1`.
  have hretr : ∀ n : ℕ,
      Nonempty (Homology n ↥(({(0 : ES 2)}ᶜ) : Set (ES 2)) ≃ₗ[ℤ] Homology n ↥(Sph 1)) := by
    intro n
    set P : Set (ES 2) := ({(0 : ES 2)}ᶜ) with hP
    have hPmem : ∀ y : ↥P, (y : ES 2) ≠ 0 := fun y => y.2
    set ret : C(↥P, ↥(Sph 1)) :=
      ⟨fun y => ⟨‖(y : ES 2)‖⁻¹ • (y : ES 2), by
        simp only [Sph, Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
          Real.norm_eq_abs, abs_norm]
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hPmem y))]⟩,
        by
          apply Continuous.subtype_mk
          exact (Continuous.inv₀ (continuous_norm.comp continuous_subtype_val)
            (fun y => norm_ne_zero_iff.mpr (hPmem y))).smul continuous_subtype_val⟩
      with hret
    have hSmem : ∀ s : ↥(Sph 1), (s : ES 2) ∈ P := by
      intro s
      simp only [hP, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have : ‖(s : ES 2)‖ = 1 := by
        have := s.2; simpa [Sph, Metric.mem_sphere, dist_zero_right] using this
      rw [h, norm_zero] at this; exact absurd this.symm one_ne_zero
    set inc : C(↥(Sph 1), ↥P) :=
      ⟨fun s => ⟨(s : ES 2), hSmem s⟩,
        Continuous.subtype_mk continuous_subtype_val hSmem⟩ with hinc
    have hri : (ret.comp inc) = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun s => Subtype.ext ?_
      have hs : ‖(s : ES 2)‖ = 1 := by
        have := s.2; simpa [Sph, Metric.mem_sphere, dist_zero_right] using this
      show ‖(s : ES 2)‖⁻¹ • (s : ES 2) = (s : ES 2)
      rw [hs, inv_one, one_smul]
    -- homotopy `inc ∘ ret ⇝ id` : straight line to the radial projection.
    set H : C(↥unitInterval × ↥P, ↥P) :=
      ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : ES 2)
            + (p.1 : ℝ) • (‖(p.2 : ES 2)‖⁻¹ • (p.2 : ES 2)), by
          simp only [hP, Set.mem_compl_iff, Set.mem_singleton_iff]
          have hy : (p.2 : ES 2) ≠ 0 := hPmem p.2
          have hcoef : (0 : ℝ) < (1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(p.2 : ES 2)‖⁻¹ := by
            have h0 := p.1.2.1
            have h1 := p.1.2.2
            have hpos : (0 : ℝ) < ‖(p.2 : ES 2)‖⁻¹ :=
              inv_pos.mpr (norm_pos_iff.mpr hy)
            rcases eq_or_lt_of_le h1 with h | h
            · have : (p.1 : ℝ) = 1 := h
              rw [this]; simp; positivity
            · nlinarith [mul_nonneg h0 (le_of_lt hpos)]
          intro hzero
          have hcombine : (1 - (p.1 : ℝ)) • (p.2 : ES 2)
              + (p.1 : ℝ) • (‖(p.2 : ES 2)‖⁻¹ • (p.2 : ES 2))
              = ((1 - (p.1 : ℝ)) + (p.1 : ℝ) * ‖(p.2 : ES 2)‖⁻¹) • (p.2 : ES 2) := by
            rw [smul_smul, add_smul]
          rw [hcombine] at hzero
          rcases smul_eq_zero.mp hzero with hc | hy0
          · exact (ne_of_gt hcoef) hc
          · exact hy hy0⟩,
        by
          apply Continuous.subtype_mk
          have hy0 : ∀ p : ↥unitInterval × ↥P, (p.2 : ES 2) ≠ 0 := fun p => hPmem p.2
          have h1 : Continuous fun p : ↥unitInterval × ↥P =>
              (1 - (p.1 : ℝ)) • (p.2 : ES 2) :=
            (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (continuous_subtype_val.comp continuous_snd)
          have h2 : Continuous fun p : ↥unitInterval × ↥P =>
              (p.1 : ℝ) • (‖(p.2 : ES 2)‖⁻¹ • (p.2 : ES 2)) :=
            (continuous_subtype_val.comp continuous_fst).smul
              (((continuous_norm.comp (continuous_subtype_val.comp continuous_snd)).inv₀
                (fun p => norm_ne_zero_iff.mpr (hy0 p))).smul
                (continuous_subtype_val.comp continuous_snd))
          exact h1.add h2⟩ with hH
    have hHom : ContinuousMap.Homotopy (ContinuousMap.id ↥P) (inc.comp ret) :=
      { toFun := H
        map_zero_left := fun y => Subtype.ext (by
          show (1 - ((0 : unitInterval) : ℝ)) • (y : ES 2)
              + ((0 : unitInterval) : ℝ) • (‖(y : ES 2)‖⁻¹ • (y : ES 2))
            = (y : ES 2)
          simp)
        map_one_left := fun y => Subtype.ext (by
          show (1 - ((1 : unitInterval) : ℝ)) • (y : ES 2)
              + ((1 : unitInterval) : ℝ) • (‖(y : ES 2)‖⁻¹ • (y : ES 2))
            = ‖(y : ES 2)‖⁻¹ • (y : ES 2)
          simp) }
    have hHE : ContinuousMap.HomotopyEquiv ↥P ↥(Sph 1) :=
      { toFun := ret
        invFun := inc
        left_inv := ⟨hHom.symm⟩
        right_inv := by
          rw [hri] }
    exact ⟨homologyEquivOfHomotopyEquiv hHE n⟩
  obtain ⟨eR⟩ := hretr k
  exact ⟨(homologyEquivHomeo eTot k).trans eR⟩

namespace HalfCircleCells

noncomputable def abscissa (t : unitInterval) : ℝ := 2 * t.val - 1

theorem abscissa_bounds (t : unitInterval) :
    -1 ≤ abscissa t ∧ abscissa t ≤ 1 := by
  dsimp [abscissa]
  constructor <;> linarith [t.property.1, t.property.2]

theorem radicand_nonneg (t : unitInterval) : 0 ≤ 1 - abscissa t ^ 2 := by
  obtain ⟨hlo, hhi⟩ := abscissa_bounds t
  nlinarith

noncomputable def param (upper : Bool) (t : unitInterval) : ↥(Sph 1) :=
  ⟨WithLp.toLp 2 ![abscissa t,
      if upper then Real.sqrt (1 - abscissa t ^ 2) else
        -Real.sqrt (1 - abscissa t ^ 2)], by
    change _ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    have hs := Real.sq_sqrt (radicand_nonneg t)
    cases upper <;> simp [Fin.sum_univ_two] <;> nlinarith⟩

theorem param_first (upper : Bool) (t : unitInterval) :
    (param upper t).val 0 = abscissa t := rfl

theorem param_second (upper : Bool) (t : unitInterval) :
    (param upper t).val 1 =
      if upper then Real.sqrt (1 - abscissa t ^ 2) else
        -Real.sqrt (1 - abscissa t ^ 2) := rfl

theorem param_continuous (upper : Bool) : Continuous (param upper) := by
  apply Continuous.subtype_mk
  unfold abscissa
  cases upper <;> (split_ifs <;> fun_prop)

theorem param_injective (upper : Bool) : Function.Injective (param upper) := by
  intro s t h
  have hx := congrArg (fun z : ↥(Sph 1) => z.val 0) h
  change 2 * s.val - 1 = 2 * t.val - 1 at hx
  apply Subtype.ext
  linarith

def half (upper : Bool) : Set ↥(Sph 1) :=
  {x | if upper then 0 ≤ x.val 1 else x.val 1 ≤ 0}

theorem param_mem (upper : Bool) (t : unitInterval) : param upper t ∈ half upper := by
  cases upper <;> simp [half, param_second, Real.sqrt_nonneg]

theorem sphere_coordinate_identity (x : ↥(Sph 1)) :
    (x.val 0)^2 + (x.val 1)^2 = 1 := by
  have hx := x.property
  change x.val ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 at hx
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at hx
  simpa [Fin.sum_univ_two] using hx

noncomputable def inverseParameter (x : ↥(Sph 1)) : unitInterval :=
  ⟨(x.val 0 + 1) / 2, by
    have hs := sphere_coordinate_identity x
    have hsq := sq_nonneg (x.val 1)
    constructor <;> nlinarith⟩

theorem abscissa_inverse (x : ↥(Sph 1)) :
    abscissa (inverseParameter x) = x.val 0 := by
  dsimp [abscissa, inverseParameter]
  ring

theorem param_inverse (upper : Bool) {x : ↥(Sph 1)} (hx : x ∈ half upper) :
    param upper (inverseParameter x) = x := by
  have hs := sphere_coordinate_identity x
  have hrad : 1 - (x.val 0)^2 = (x.val 1)^2 := by linarith
  apply Subtype.ext
  ext i
  fin_cases i
  · exact abscissa_inverse x
  · show (param upper (inverseParameter x)).val 1 = x.val 1
    rw [param_second, abscissa_inverse, hrad, Real.sqrt_sq_eq_abs]
    cases upper
    · have hneg : x.val 1 ≤ 0 := hx
      simp [abs_of_nonpos hneg]
    · have hpos : 0 ≤ x.val 1 := hx
      simp [abs_of_nonneg hpos]

theorem param_range (upper : Bool) : Set.range (param upper) = half upper := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact param_mem upper t
  · intro hx
    exact ⟨inverseParameter x, param_inverse upper hx⟩

/-- The face parameter is evaluated at the sole coordinate of the 1-cube. -/
noncomputable def cell (upper : Bool) (h : C(↥(Sph 1), Ω))
    (hinj : Function.Injective h) : Cell 1 where
  toFun x := h (param upper (x 0))
  cont := h.continuous.comp ((param_continuous upper).comp (continuous_apply 0))
  inj := by
    intro x y hxy
    have hcoord := param_injective upper (hinj hxy)
    funext i
    fin_cases i
    exact hcoord

theorem cell_range (upper : Bool) (h : C(↥(Sph 1), Ω))
    (hinj : Function.Injective h) :
    Set.range (cell upper h hinj).toFun = h '' half upper := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨param upper (x 0), param_mem upper (x 0), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun _ => inverseParameter x, ?_⟩
    change h (param upper (inverseParameter x)) = h x
    rw [param_inverse upper hx]

end HalfCircleCells

namespace AcyclicCoverHomology

theorem nonempty_of_zero_equiv {X : Type*} [TopologicalSpace X]
    (e : Homology 0 X ≃ₗ[ℤ] ℤ) : Nonempty X := by
  classical
  by_contra hn
  letI : IsEmpty X := not_nonempty_iff.mp hn
  letI : IsEmpty (SingularSimplex 0 X) := ⟨fun σ => isEmptyElim (simplexZeroPoint σ)⟩
  letI : Subsingleton (SingularChain 0 X) := inferInstance
  letI : Subsingleton (Homology 0 X) := inferInstance
  have h := congrArg e (Subsingleton.elim (e.symm 0) (e.symm 1))
  have h01 : (0 : ℤ) = 1 := by simpa only [LinearEquiv.apply_symm_apply] using h
  exact zero_ne_one h01

/-- Closed-set complement form, including the concrete subtype comparisons
needed to apply the natural Mayer--Vietoris connecting map. -/
noncomputable def complementConnecting (Y Z : Set Ω)
    (hY : IsClosed Y) (hZ : IsClosed Z)
    (hYa : IsAcyclic ↥(Yᶜ : Set Ω)) (hZa : IsAcyclic ↥(Zᶜ : Set Ω)) :
    Homology 1 ↥((Y ∩ Z)ᶜ : Set Ω) ≃ₗ[ℤ] reducedZero ↥((Y ∪ Z)ᶜ : Set Ω) := by
  let X := ↥((Y ∩ Z)ᶜ : Set Ω)
  let U : Set X := {x | x.val ∉ Y}
  let V : Set X := {x | x.val ∉ Z}
  have hUo : IsOpen U := hY.isOpen_compl.preimage continuous_subtype_val
  have hVo : IsOpen V := hZ.isOpen_compl.preimage continuous_subtype_val
  have hcover : U ∪ V = Set.univ := by
    ext x
    change (x.val ∉ Y ∨ x.val ∉ Z) ↔ True
    constructor
    · intro _; trivial
    · intro _
      exact not_and_or.mp x.property
  let eU : ↥U ≃ₜ ↥(Yᶜ : Set Ω) := relComplHomeo Set.inter_subset_left
  let eV : ↥V ≃ₜ ↥(Zᶜ : Set Ω) := relComplHomeo Set.inter_subset_right
  have hUa : IsAcyclic ↥U := IsAcyclic.congr eU.symm hYa
  have hVa : IsAcyclic ↥V := IsAcyclic.congr eV.symm hZa
  letI : Nonempty ↥U := nonempty_of_zero_equiv hUa.1.some
  letI : Nonempty ↥V := nonempty_of_zero_equiv hVa.1.some
  let eIntersection : ↥(U ∩ V) ≃ₜ ↥((Y ∪ Z)ᶜ : Set Ω) :=
    { toFun := fun x => ⟨x.val.val, by
        rintro (hy | hz)
        · exact x.property.1 hy
        · exact x.property.2 hz⟩
      invFun := fun x => ⟨⟨x.val, fun h => x.property (Or.inl h.1)⟩,
        ⟨fun h => x.property (Or.inl h), fun h => x.property (Or.inr h)⟩⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        (fun x : ↥(U ∩ V) => by
          rintro (hy | hz)
          · exact x.property.1 hy
          · exact x.property.2 hz)
      continuous_invFun := (continuous_subtype_val.subtype_mk
        (fun x : ↥((Y ∪ Z)ᶜ : Set Ω) => fun h => x.property (Or.inl h.1))).subtype_mk
        (fun x : ↥((Y ∪ Z)ᶜ : Set Ω) =>
          ⟨fun h => x.property (Or.inl h), fun h => x.property (Or.inr h)⟩) }
  exact (connectingEquiv U V hUo hVo hcover hUa hVa).trans
    (CircleRank.reducedHomotopyEquiv eIntersection.toHomotopyEquiv)

/-- The five-term calculation reduces to a concrete H₁ equivalence for
the twice-punctured ambient sphere. -/
noncomputable def complementZeroEquiv (Y Z : Set Ω)
    (hY : IsClosed Y) (hZ : IsClosed Z)
    (hYa : IsAcyclic ↥(Yᶜ : Set Ω)) (hZa : IsAcyclic ↥(Zᶜ : Set Ω))
    (eAmbient : Homology 1 ↥((Y ∩ Z)ᶜ : Set Ω) ≃ₗ[ℤ] ℤ) :
    Homology 0 ↥((Y ∪ Z)ᶜ : Set Ω) ≃ₗ[ℤ] (ℤ × ℤ) :=
  ordinaryZeroEquiv ((complementConnecting Y Z hY hZ hYa hZa).symm.trans eAmbient)

end AcyclicCoverHomology

/-- **Strickland Thm 21.1, `k = 1`.**  `Ω ∖ (embedded circle)` has degree-zero
homology `ℤ²` (equivalently: exactly two path-component classes). -/
theorem sphereEmbeddedCircleComplementHomology (h : C(↥(Sph 1), Ω)) (hinj : Function.Injective h) :
    Nonempty (Homology 0 ↥((Set.range h)ᶜ : Set Ω) ≃ₗ[ℤ] (ℤ × ℤ)) := by
  classical
  -- two closed half-circles of `Sph 1` (poles at `±e₁`) and their images.
  set e0 : ↥(Sph 1) := ⟨EuclideanSpace.single 0 1, by
    simp [Sph, Metric.mem_sphere, dist_zero_right]⟩ with he0
  set w0 : ↥(Sph 1) := ⟨EuclideanSpace.single 0 (-1), by
    simp [Sph, Metric.mem_sphere, dist_zero_right]⟩ with hw0
  set arcP : Set ↥(Sph 1) := {x | 0 ≤ (x : EuclideanSpace ℝ (Fin 2)) 1} with harcP
  set arcM : Set ↥(Sph 1) := {x | (x : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0} with harcM
  have hcoord : Continuous fun x : ↥(Sph 1) => (x : EuclideanSpace ℝ (Fin 2)) 1 := by
    fun_prop
  have harcClosedP : IsClosed arcP := isClosed_le continuous_const hcoord
  have harcClosedM : IsClosed arcM := isClosed_le hcoord continuous_const
  -- each closed half-circle is an embedded 1-cell (homeomorphic to `Cube 1`).
  have harcCellP : ∃ gp : Cell 1, Set.range gp.toFun = h '' arcP := by
    exact ⟨HalfCircleCells.cell true h hinj, HalfCircleCells.cell_range true h hinj⟩
  have harcCellM : ∃ gm : Cell 1, Set.range gm.toFun = h '' arcM := by
    exact ⟨HalfCircleCells.cell false h hinj, HalfCircleCells.cell_range false h hinj⟩
  set Y : Set Ω := h '' arcP with hY
  set Z : Set Ω := h '' arcM with hZ
  have hYcl : IsClosed Y := (harcClosedP.isCompact.image h.continuous).isClosed
  have hZcl : IsClosed Z := (harcClosedM.isCompact.image h.continuous).isClosed
  have hYacyc : IsAcyclic ↥(Yᶜ : Set Ω) := by
    obtain ⟨gp, hgp⟩ := harcCellP
    exact IsAcyclic.congr (Homeomorph.setCongr (congrArg (·ᶜ) hgp)) (embeddedCellComplementAcyclic 1 gp)
  have hZacyc : IsAcyclic ↥(Zᶜ : Set Ω) := by
    obtain ⟨gm, hgm⟩ := harcCellM
    exact IsAcyclic.congr (Homeomorph.setCongr (congrArg (·ᶜ) hgm)) (embeddedCellComplementAcyclic 1 gm)
  have hArcCover : arcP ∪ arcM = Set.univ := by
    ext x; simp only [harcP, harcM, Set.mem_union, Set.mem_setOf_eq, Set.mem_univ,
      iff_true]; exact le_total _ _
  have hYZunion : Y ∪ Z = Set.range h := by
    rw [hY, hZ, ← Set.image_union, hArcCover, Set.image_univ]
  have hYZinter : Y ∩ Z = h '' (arcP ∩ arcM) := by
    rw [hY, hZ, ← Set.InjOn.image_inter hinj.injOn (Set.subset_univ _) (Set.subset_univ _)]
  have hPolesEq : arcP ∩ arcM = {e0, w0} := by
    have hnrm : ∀ x : ↥(Sph 1),
        ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 + ((x : EuclideanSpace ℝ (Fin 2)) 1) ^ 2 = 1 := by
      intro x
      have hx : ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        have := x.2
        simpa [Sph, Metric.mem_sphere, dist_zero_right] using this
      have hsum : (∑ i : Fin 2, ‖(x : EuclideanSpace ℝ (Fin 2)) i‖ ^ 2) = 1 := by
        have h2 := congrArg (fun r : ℝ => r ^ 2)
          (EuclideanSpace.norm_eq (x : EuclideanSpace ℝ (Fin 2)))
        simp only at h2
        rw [hx, one_pow, Real.sq_sqrt
          (Finset.sum_nonneg (fun i _ => sq_nonneg _))] at h2
        exact h2.symm
      rw [Fin.sum_univ_two] at hsum
      simpa [Real.norm_eq_abs, sq_abs] using hsum
    ext x
    simp only [harcP, harcM, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp, hm⟩
      have h1 : (x : EuclideanSpace ℝ (Fin 2)) 1 = 0 := le_antisymm hm hp
      have h0 : ((x : EuclideanSpace ℝ (Fin 2)) 0) ^ 2 = 1 := by
        have := hnrm x; rw [h1] at this; linarith
      have hxext : ∀ c : ℝ, (x : EuclideanSpace ℝ (Fin 2)) 0 = c →
          (x : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 c := by
        intro c hc
        ext i
        fin_cases i
        · simpa [EuclideanSpace.single_apply] using hc
        · simpa [EuclideanSpace.single_apply] using h1
      have h0' : (x : EuclideanSpace ℝ (Fin 2)) 0 * (x : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by
        rw [← sq]; exact h0
      rcases mul_self_eq_one_iff.mp h0' with h | h
      · exact Or.inl (Subtype.ext (hxext 1 h))
      · exact Or.inr (Subtype.ext (hxext (-1) h))
    · rintro (rfl | rfl)
      · exact ⟨by simp [he0, EuclideanSpace.single_apply],
          by simp [he0, EuclideanSpace.single_apply]⟩
      · exact ⟨by simp [hw0, EuclideanSpace.single_apply],
          by simp [hw0, EuclideanSpace.single_apply]⟩
  have hhe0w0 : h e0 ≠ h w0 := by
    intro heq
    have := hinj heq
    rw [he0, hw0] at this
    have h1 := congrArg (fun t : ↥(Sph 1) => (t : EuclideanSpace ℝ (Fin 2)) 0) this
    simp only [EuclideanSpace.single_apply, if_pos rfl] at h1
    norm_num at h1
  -- `(Y ∩ Z)ᶜ = (range h)ᶜ ∪ (Yᶜ ∩ Zᶜ)`-complement analysis via ordinary MayerVietoris
  -- for the closed cover `Y, Z` of `range h`.  `Yᶜ, Zᶜ` acyclic; `(Y∩Z)ᶜ` is a
  -- twice-punctured sphere, so `H₀ ≅ ℤ`, `H₁ ≅ ℤ` (`twoPunct_homology`,
  -- `circle_H1_equiv_Z`, and `H₀(S¹) ≅ ℤ`).  The reduced MayerVietoris five-term sequence
  --   `0 → H₁((Y∩Z)ᶜ) → H₀((range h)ᶜ) → H₀(Yᶜ) ⊕ H₀(Zᶜ) → H₀((Y∩Z)ᶜ) → 0`
  -- becomes `0 → ℤ → H₀((range h)ᶜ) → ℤ² → ℤ → 0` and splits, giving `ℤ²`.
  obtain ⟨ePuncture⟩ := twoPunct_homology (h e0) (h w0) hhe0w0 1
  obtain ⟨eCircle⟩ := circle_H1_equiv_Z
  have hIntersection : Y ∩ Z = {h e0, h w0} := by
    rw [hYZinter, hPolesEq, Set.image_pair]
  let eAmbient : Homology 1 ↥((Y ∩ Z)ᶜ : Set Ω) ≃ₗ[ℤ] ℤ :=
    (homologyEquivHomeo (Homeomorph.setCongr (congrArg (·ᶜ) hIntersection)) 1).trans
      (ePuncture.trans eCircle)
  let eComplement := AcyclicCoverHomology.complementZeroEquiv Y Z
    hYcl hZcl hYacyc hZacyc eAmbient
  exact ⟨(homologyEquivHomeo
    (Homeomorph.setCongr (congrArg (·ᶜ) hYZunion.symm)) 0).trans eComplement⟩

namespace NormSphereTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem unit_ne_zero (x : Metric.sphere (0 : E) 1) : x.val ≠ 0 := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  intro h
  rw [h, norm_zero] at hx
  norm_num at hx

theorem image_norm_pos (L : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) :
    0 < ‖L x.val‖ := by
  apply norm_pos_iff.mpr
  intro h
  exact unit_ne_zero x (L.injective (by simpa using h))

noncomputable def map (L : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : F) 1 :=
  ⟨‖L x.val‖⁻¹ • L x.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (ne_of_gt (image_norm_pos L x))⟩

theorem map_continuous (L : E ≃L[ℝ] F) : Continuous (map L) := by
  have hL : Continuous (fun x : Metric.sphere (0 : E) 1 => L x.val) :=
    L.continuous.comp continuous_subtype_val
  exact (((continuous_norm.comp hL).inv₀
    (fun x => ne_of_gt (image_norm_pos L x))).smul hL).subtype_mk _

theorem map_symm_map (L : E ≃L[ℝ] F) (x : Metric.sphere (0 : E) 1) :
    map L.symm (map L x) = x := by
  have hx : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  have hpos : 0 < ‖L x.val‖ := image_norm_pos L x
  have hL : L.symm (map L x).val = ‖L x.val‖⁻¹ • x.val := by
    change L.symm (‖L x.val‖⁻¹ • L x.val) = _
    rw [map_smul, L.symm_apply_apply]
  apply Subtype.ext
  change ‖L.symm (map L x).val‖⁻¹ • L.symm (map L x).val = x.val
  rw [hL, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hx, mul_one,
    inv_inv, smul_smul, mul_inv_cancel₀ (ne_of_gt hpos), one_smul]

noncomputable def homeomorph (L : E ≃L[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 where
  toFun := map L
  invFun := map L.symm
  left_inv := map_symm_map L
  right_inv := map_symm_map L.symm
  continuous_toFun := map_continuous L
  continuous_invFun := map_continuous L.symm

noncomputable def planeCoordinates : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

/-- Transport between the round circle and the square unit boundary. -/
noncomputable def circleSquare :
    ↥(Sph 1) ≃ₜ Metric.sphere (0 : ℝ × ℝ) 1 := homeomorph planeCoordinates

def boundaryInclusion : Metric.sphere (0 : ℝ × ℝ) 1 → StandardDisk :=
  fun x => ⟨x.val, mem_closedBall_zero_iff.mpr
    (mem_sphere_zero_iff_norm.mp x.property).le⟩

theorem boundaryInclusion_continuous : Continuous boundaryInclusion :=
  continuous_subtype_val.subtype_mk _

theorem boundaryInclusion_injective : Function.Injective boundaryInclusion := by
  intro x y h
  exact Subtype.ext (congrArg (Subtype.val : StandardDisk → ℝ × ℝ) h)

theorem boundaryInclusion_range :
    Set.range boundaryInclusion = {x : StandardDisk | ‖x.val‖ = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_sphere_zero_iff_norm.mp y.property
  · intro hx
    exact ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩, Subtype.ext rfl⟩

noncomputable def boundaryMap (f : C(StandardDisk, Ω)) : C(↥(Sph 1), Ω) :=
  ⟨fun x => f (boundaryInclusion (circleSquare x)),
    f.continuous.comp (boundaryInclusion_continuous.comp circleSquare.continuous)⟩

theorem boundaryMap_injective (f : C(StandardDisk, Ω)) (hf : Function.Injective f) :
    Function.Injective (boundaryMap f) :=
  hf.comp (boundaryInclusion_injective.comp circleSquare.injective)

theorem boundaryMap_range (f : C(StandardDisk, Ω)) :
    Set.range (boundaryMap f) = f '' {x : StandardDisk | ‖x.val‖ = 1} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨boundaryInclusion (circleSquare x),
      mem_sphere_zero_iff_norm.mp (circleSquare x).property, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    let y : Metric.sphere (0 : ℝ × ℝ) 1 :=
      ⟨x.val, mem_sphere_zero_iff_norm.mpr hx⟩
    refine ⟨circleSquare.symm y, ?_⟩
    change f (boundaryInclusion (circleSquare (circleSquare.symm y))) = f x
    rw [circleSquare.apply_symm_apply]
    rfl

end NormSphereTransport

/-! ## Local path-connectedness of `Ω`, and connectedness from acyclicity

/-! **Plain-language purpose of this block.**
This block converts algebraic degree-zero homology into statements about path components of a
complement. Ordinary H₀ has one ℤ-generator per path component; reduced H₀ removes one global
generator. Thus reduced H₀ ≅ ℤ is the algebraic signature of two components once the comparison
theorem is available.
-/

Local path-connectedness is a local property, exactly like `LocallyConnectedSpace` above:
glue it from an open cover by pieces each homeomorphic to `ES 2` (which is locally
path-connected, being a normed — hence locally convex — space). -/

theorem locallyPathConnected_of_open_neighborhoods {X : Type*} [TopologicalSpace X]
    (hnbhd : ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ LocallyPathConnectedSpace ↥W) :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x => ?_⟩
  obtain ⟨W, hWo, hxW, hWlpc⟩ := hnbhd x
  letI : LocallyPathConnectedSpace ↥W := hWlpc
  let wx : ↥W := ⟨x, hxW⟩
  have he : Topology.IsOpenEmbedding (Subtype.val : ↥W → X) := hWo.isOpenEmbedding_subtypeVal
  have hbW : (nhds x).HasBasis (fun s : Set ↥W => s ∈ nhds wx ∧ IsPathConnected s)
      (fun s => Subtype.val '' s) := by
    show (nhds (Subtype.val wx)).HasBasis (fun s : Set ↥W => s ∈ nhds wx ∧ IsPathConnected s)
      (fun s => Subtype.val '' s)
    rw [← he.map_nhds_eq wx]
    exact (path_connected_basis wx).map Subtype.val
  refine hbW.to_hasBasis (fun i hi => ⟨Subtype.val '' i, ⟨hbW.mem_of_mem hi,
    hi.2.image continuous_subtype_val⟩, le_refl _⟩)
    (fun t ht => hbW.mem_iff.mp ht.1)

theorem sphere_locallyPathConnected : LocallyPathConnectedSpace Ω := by
  apply locallyPathConnected_of_open_neighborhoods
  intro x
  have hpole : ∃ a : Ω, x ≠ a := by
    by_cases hx : x = northPole 2
    · exact ⟨southPole 2, by rw [hx]; exact north_ne_south 2⟩
    · exact ⟨northPole 2, hx⟩
  obtain ⟨a, hxa⟩ := hpole
  exact ⟨{a}ᶜ, isOpen_compl_singleton, hxa,
    (sphereMinusPointHomeo 2 a).isOpenEmbedding.locallyPathConnectedSpace⟩

/-- A nonempty acyclic subset of `Ω` is connected: acyclicity forces `descendedAugmentation`
injective, which (via `H0EquivPi0`/`componentH0`) forces `ZerothHomotopy` to be a singleton,
i.e. the space is path-connected, hence connected. -/
theorem isConnected_of_isAcyclic {X : Set Ω} (hne : X.Nonempty) (hac : IsAcyclic ↥X) :
    IsConnected X := by
  haveI : Nonempty ↥X := hne.to_subtype
  have hinj : Function.Injective (descendedAugmentation (X := ↥X)) := hac.aug_injective
  have hss : Subsingleton (ZerothHomotopy ↥X) := by
    refine ⟨fun a b => ?_⟩
    induction a using ZerothHomotopy.rec with
    | mk x =>
      induction b using ZerothHomotopy.rec with
      | mk y =>
        have haugx : descendedAugmentation (X := ↥X) (pointH0 x) = 1 :=
          AcyclicCoverHomology.point_augmentation x
        have haugy : descendedAugmentation (X := ↥X) (pointH0 y) = 1 :=
          AcyclicCoverHomology.point_augmentation y
        have heq : pointH0 x = pointH0 y := hinj (by rw [haugx, haugy])
        have hpi := congrArg (H0ToPi0 (X := ↥X)) heq
        rw [H0ToPi0_pointH0, H0ToPi0_pointH0] at hpi
        exact Finsupp.single_left_injective one_ne_zero hpi
  haveI hpcs : PathConnectedSpace ↥X :=
    pathConnectedSpace_iff_zerothHomotopy.mpr ⟨inferInstance, hss⟩
  exact (isPathConnected_iff_pathConnectedSpace.mpr hpcs).isConnected

/-- The unit square `Cube 2` is homeomorphic to the standard (sup-norm) disk. -/
noncomputable def cube2Disk : Cube 2 ≃ₜ StandardDisk :=
  (Homeomorph.piFinTwo (fun _ => unitInterval)).trans
    ((Homeomorph.Set.prod (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)).symm.trans
      (rectangle_disk (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)).some)

/-- **Strickland Prop 21.15.**  A continuous injection of the closed disk into `Ω`
sends the open disk to an open set. -/
theorem openImageOfBallEmbedding
    (f : C(Metric.closedBall (0 : ℝ × ℝ) 1, Ω)) (hinj : Function.Injective f) :
    IsOpen (f '' {x | ‖(x : ℝ × ℝ)‖ < 1}) := by
  classical
  -- `∂D` carries a continuous injection to `Ω` (`Sph 1 ≃ₜ ∂D`, then `f`); this is the
  -- embedded circle whose complement `K` we analyse via sphereEmbeddedCircleComplementHomology.  The homeomorphism
  -- between the round circle `Sph 1` and the `sup`-norm unit circle of `ℝ²` is the
  -- one standard fact left open here.
  have hbdHomeo : ∃ hc : C(↥(Sph 1), Ω), Function.Injective hc ∧
      Set.range hc = f '' {x : ↥(Metric.closedBall (0 : ℝ × ℝ) 1) | ‖(x : ℝ × ℝ)‖ = 1} := by
    exact ⟨NormSphereTransport.boundaryMap f,
      NormSphereTransport.boundaryMap_injective f hinj,
      NormSphereTransport.boundaryMap_range f⟩
  obtain ⟨hc, hcInj, hcRange⟩ := hbdHomeo
  obtain ⟨_eK⟩ := sphereEmbeddedCircleComplementHomology hc hcInj
  set K : Set Ω := (Set.range hc)ᶜ with hK
  set V₁ : Set Ω := f '' {x : ↥(Metric.closedBall (0 : ℝ × ℝ) 1) | ‖(x : ℝ × ℝ)‖ < 1}
    with hV1
  set V₂ : Set Ω := (Set.range f)ᶜ with hV2
  have hKopen : IsOpen K := by
    rw [hK, isOpen_compl_iff]; exact (isCompact_range hc.continuous).isClosed
  have hmemD : ∀ x : ↥(Metric.closedBall (0 : ℝ × ℝ) 1), ‖(x : ℝ × ℝ)‖ ≤ 1 :=
    fun x => mem_closedBall_zero_iff.mp x.2
  -- `range f = f '' D = range hc ∪ V₁`, since `D = ∂D ∪ int D`
  have hDdecomp : Set.range f = Set.range hc ∪ V₁ := by
    rw [hcRange, hV1, ← Set.image_union, ← Set.image_univ]
    apply congrArg (f '' ·)
    ext x
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, true_iff]
    rcases lt_or_eq_of_le (hmemD x) with h | h
    · exact Or.inr h
    · exact Or.inl h
  -- `V₁ ⊆ K` : the open disk and the boundary circle have disjoint `f`-images
  have hV1subK : V₁ ⊆ K := by
    rw [hV1, hK, hcRange, Set.subset_compl_iff_disjoint_right, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    rw [← (hinj hpq : q = p)] at hp
    exact absurd hq (ne_of_lt hp)
  -- `V₂ ⊆ K` : points off `range f` are certainly off `range hc ⊆ range f`
  have hV2subK : V₂ ⊆ K := by
    rw [hK, hV2, hcRange]
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and] at hx ⊢
    rintro p - rfl
    exact hx ⟨p, rfl⟩
  -- `V₁` is connected (continuous image of the connected open ball)
  have hV1conn : IsConnected V₁ := by
    haveI : ConnectedSpace ↥(Metric.ball (0 : ℝ × ℝ) 1) :=
      Subtype.connectedSpace ⟨⟨0, by simp⟩, (convex_ball 0 1).isPreconnected⟩
    set incl : ↥(Metric.ball (0 : ℝ × ℝ) 1) → ↥(Metric.closedBall (0 : ℝ × ℝ) 1) := fun y =>
      ⟨(y : ℝ × ℝ), Metric.ball_subset_closedBall y.2⟩ with hincl
    have hinclCont : Continuous incl :=
      Continuous.subtype_mk continuous_subtype_val _
    have hrange : V₁ = Set.range (fun y => f (incl y)) := by
      rw [hV1]; ext a
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨(x : ℝ × ℝ), mem_ball_zero_iff.mpr hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact ⟨incl y, mem_ball_zero_iff.mp y.2, rfl⟩
    rw [hrange, ← Set.image_univ]
    exact isConnected_univ.image _ (f.continuous.comp hinclCont).continuousOn
  -- `V₂ = (range f)ᶜ` is connected: `range f` is an embedded closed disk (2-cell),
  -- so by embeddedCellComplementAcyclic its complement is acyclic, hence connected.
  have hV2conn : IsConnected V₂ := by
    set g2 : Cell 2 := ⟨fun c => f (cube2Disk c), f.continuous.comp cube2Disk.continuous,
      hinj.comp cube2Disk.injective⟩ with hg2
    have hrange2 : Set.range g2.toFun = Set.range f := by
      show Set.range (f ∘ cube2Disk) = Set.range f
      rw [Set.range_comp, cube2Disk.surjective.range_eq, Set.image_univ]
    have hac2 : IsAcyclic ↥((Set.range f)ᶜ : Set Ω) :=
      IsAcyclic.congr (Homeomorph.setCongr (congrArg (·ᶜ) hrange2)) (embeddedCellComplementAcyclic 2 g2)
    have hne2 : V₂.Nonempty := by
      rw [hV2, ← hrange2]
      exact cell_range_ne_univ g2
    exact isConnected_of_isAcyclic hne2 hac2
  have hDisj : Disjoint V₁ V₂ := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hx2
    exact hx2 ⟨p, rfl⟩
  have hCover : V₁ ∪ V₂ = K := by
    apply Set.Subset.antisymm (Set.union_subset hV1subK hV2subK)
    intro x hx
    by_cases hxr : x ∈ Set.range f
    · rw [hDdecomp] at hxr
      rcases hxr with hh | hv
      · exact absurd hh hx
      · exact Or.inl hv
    · exact Or.inr hxr
  -- `Ω = S²` is locally connected (it is locally Euclidean).  (Left open here.)
  haveI hLC : LocallyConnectedSpace Ω := by
    exact sphere_locallyConnected
  obtain ⟨p, hp⟩ := hV1conn.nonempty
  obtain ⟨pq, hpq⟩ := hV2conn.nonempty
  have hpK : p ∈ K := hV1subK hp
  have hpqK : pq ∈ K := hV2subK hpq
  have hV1Cp : V₁ ⊆ connectedComponentIn K p :=
    hV1conn.isPreconnected.subset_connectedComponentIn hp hV1subK
  have hV2Cq : V₂ ⊆ connectedComponentIn K pq :=
    hV2conn.isPreconnected.subset_connectedComponentIn hpq hV2subK
  -- `V₁` and `V₂` lie in *different* components of `K`: if they coincided, `K` itself
  -- would be connected, hence (`Ω` locally path-connected, `K` open) path-connected,
  -- forcing `H₀(K) ≅ ℤ` — contradicting `H₀(K) ≅ ℤ²` (sphereEmbeddedCircleComplementHomology).
  have hne : connectedComponentIn K p ≠ connectedComponentIn K pq := by
    intro hCeq
    have hKsub : K ⊆ connectedComponentIn K p := by
      intro y hy
      rw [← hCover] at hy
      rcases hy with h1 | h2
      · exact hV1Cp h1
      · rw [hCeq]; exact hV2Cq h2
    have hKeq : connectedComponentIn K p = K :=
      Set.Subset.antisymm (connectedComponentIn_subset K p) hKsub
    have hKconn : IsPreconnected K :=
      hKeq ▸ (isPreconnected_connectedComponentIn (F := K) (x := p))
    haveI : LocallyPathConnectedSpace Ω := sphere_locallyPathConnected
    have hKpc : IsPathConnected K :=
      hKopen.isConnected_iff_isPathConnected.mp ⟨⟨p, hpK⟩, hKconn⟩
    haveI hpcs : PathConnectedSpace ↥K := isPathConnected_iff_pathConnectedSpace.mp hKpc
    have hzss : Subsingleton (ZerothHomotopy ↥K) :=
      (pathConnectedSpace_iff_zerothHomotopy.mp hpcs).2
    haveI : Unique (ZerothHomotopy ↥K) := uniqueOfSubsingleton (Classical.arbitrary _)
    have eZ : (ZerothHomotopy ↥K →₀ ℤ) ≃ₗ[ℤ] ℤ :=
      { toFun := fun c => c default
        invFun := fun n => Finsupp.single default n
        map_add' := by intro a b; simp
        map_smul' := by intro a b; simp
        left_inv := fun c => (Finsupp.unique_single c).symm
        right_inv := fun n => by simp }
    have eH0 : Homology 0 ↥K ≃ₗ[ℤ] ℤ := (H0EquivPi0 (X := ↥K)).trans eZ
    have hcontra : (ℤ : Type) ≃ₗ[ℤ] (ℤ × ℤ) := eH0.symm.trans _eK
    have hrank : Module.finrank ℤ ℤ = Module.finrank ℤ (ℤ × ℤ) :=
      LinearEquiv.finrank_eq hcontra
    simp [Module.finrank_self, Module.finrank_prod] at hrank
  -- hence `V₁` is exactly the component of `p`.
  have hV1comp : V₁ = connectedComponentIn K p := by
    refine Set.Subset.antisymm hV1Cp (fun x hx => ?_)
    have hxK : x ∈ K := connectedComponentIn_subset K p hx
    rw [← hCover] at hxK
    rcases hxK with h1 | h2
    · exact h1
    · exact absurd
        (by rw [connectedComponentIn_eq hx, connectedComponentIn_eq (hV2Cq h2)])
        hne
  rw [hV1] at hV1comp ⊢
  rw [hV1comp]
  exact hKopen.connectedComponentIn

/-- **Planar invariance of domain.** -/
theorem planarIoD {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (h : W → ℝ × ℝ) (hcont : Continuous h) (hinj : Function.Injective h) :
    IsOpen (h '' Set.univ) := by
  classical
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨z, -, rfl⟩
  obtain ⟨r, hr0, hrW⟩ := Metric.isOpen_iff.mp hW z.1 z.2
  set ρ : ℝ := r / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  -- affine chart of the closed unit disk onto the disk of radius `ρ` around `z`
  set chart : ↥(Metric.closedBall (0 : ℝ × ℝ) 1) → W := fun x =>
    ⟨z.1 + ρ • (x : ℝ × ℝ), by
      apply hrW
      have hx1 : ‖(x : ℝ × ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      rw [norm_smul, Real.norm_of_nonneg hρ0.le]
      nlinarith [norm_nonneg (x : ℝ × ℝ)]⟩ with hchart
  have hchartCont : Continuous chart := by
    apply Continuous.subtype_mk
    exact continuous_const.add ((continuous_subtype_val.const_smul ρ))
  have hchartInj : Function.Injective chart := by
    intro x y hxy
    have hv := congrArg (Subtype.val) hxy
    simp only [hchart] at hv
    apply Subtype.ext
    exact smul_right_injective (ℝ × ℝ) (ne_of_gt hρ0) (add_left_cancel hv)
  have hchart0 : (chart ⟨0, by simp⟩ : W) = z := by
    apply Subtype.ext
    simp [hchart]
  -- `h ∘ chart` : continuous injection of the closed disk into `ℝ²`
  set F : ↥(Metric.closedBall (0 : ℝ × ℝ) 1) → ℝ × ℝ := fun x => h (chart x) with hF
  have hFcont : Continuous F := hcont.comp hchartCont
  have hFinj : Function.Injective F := fun x y hxy => hchartInj (hinj hxy)
  -- one-point compactification `ℝ² ↪ Ω` (`ℝ² ≃ₜ EuclideanSpace ℝ (Fin 2)`,
  -- `OnePoint (…) ≃ₜ Sph 2`), which is a continuous injection
  obtain ⟨cpt⟩ : Nonempty (OnePoint (EuclideanSpace ℝ (Fin 2)) ≃ₜ Ω) :=
    ⟨onePointEquivSphereOfFinrankEq (by
      simp [finrank_euclideanSpace, Fintype.card_fin])⟩
  set toEC : ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (Homeomorph.finTwoArrow (X := ℝ)).symm.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph with htoEC
  set embed : ℝ × ℝ → Ω := fun y => cpt ((toEC y : EuclideanSpace ℝ (Fin 2)) : OnePoint _)
    with hembed
  have hembedCont : Continuous embed :=
    cpt.continuous.comp (OnePoint.continuous_coe.comp toEC.continuous)
  have hembedInj : Function.Injective embed := by
    intro y y' hyy
    exact toEC.injective (OnePoint.coe_injective (cpt.injective hyy))
  -- push `F` to `Ω` and invoke `openImageOfBallEmbedding`
  set G : C(↥(Metric.closedBall (0 : ℝ × ℝ) 1), Ω) :=
    ⟨fun x => embed (F x), hembedCont.comp hFcont⟩ with hG
  have hGinj : Function.Injective G := fun x y hxy => hFinj (hembedInj hxy)
  have hopen := openImageOfBallEmbedding G hGinj
  -- transport the open set back to `ℝ²` along the injective continuous `embed`
  refine ⟨embed ⁻¹' (G '' {x | ‖(x : ℝ × ℝ)‖ < 1}), ?_, hopen.preimage hembedCont, ?_⟩
  · -- `O ⊆ h '' univ`
    rintro x hx
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_setOf_eq] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    have hfw : F w = x := hembedInj (by simpa [hG] using hwx)
    exact ⟨chart w, Set.mem_univ _, by rw [← hfw]⟩
  · -- `h z ∈ O`
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_setOf_eq]
    refine ⟨⟨0, by simp⟩, by simp, ?_⟩
    show embed (F ⟨(0 : ℝ × ℝ), by simp⟩) = embed (h z)
    rw [hF]
    exact congrArg (fun p : W => embed (h p)) hchart0

theorem disk_chart_maps_frontier_to_sphere
    {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk)
    {x : ℝ × ℝ} (hxS : x ∈ S) (hxfr : x ∈ frontier S) :
    (e ⟨x, hxS⟩ : ℝ × ℝ) ∈ Metric.sphere (0 : ℝ × ℝ) 1 := by
  by_contra hnot
  -- so `e ⟨x,_⟩` is in the open unit disk
  have hball : ‖(e ⟨x, hxS⟩ : ℝ × ℝ)‖ < 1 := by
    have hle : ‖(e ⟨x, hxS⟩ : ℝ × ℝ)‖ ≤ 1 := by
      have h2 := (e ⟨x, hxS⟩).2
      simp only [StandardDisk, Metric.mem_closedBall, dist_zero_right] at h2
      exact h2
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exact absurd (by simpa [Metric.mem_sphere, dist_zero_right] using h) hnot
  -- `g := Subtype.val ∘ e.symm : StandardDisk → ℝ²`, restrict to the open ball
  set g : StandardDisk → ℝ × ℝ := fun y => (e.symm y : ℝ × ℝ) with hg
  have hgc : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have hgi : Function.Injective g := fun y y' hyy =>
    e.symm.injective (Subtype.ext hyy)
  -- open ball in ℝ² as an open subset
  set Bo : Set (ℝ × ℝ) := {y | ‖y‖ < 1} with hBo
  have hBoOpen : IsOpen Bo := by
    simpa [hBo] using (isOpen_lt continuous_norm continuous_const)
  have hBoSub : Bo ⊆ StandardDisk := fun y hy => by
    simp only [StandardDisk, Metric.mem_closedBall, dist_zero_right]; exact le_of_lt hy
  -- restrict `g` to `Bo`
  set g' : Bo → ℝ × ℝ := fun y => g ⟨y.1, hBoSub y.2⟩ with hg'
  have hg'c : Continuous g' := hgc.comp (by fun_prop)
  have hg'i : Function.Injective g' := by
    intro y y' hyy
    have h1 : (⟨(y : ℝ × ℝ), hBoSub y.2⟩ : StandardDisk)
        = ⟨(y' : ℝ × ℝ), hBoSub y'.2⟩ := hgi hyy
    exact Subtype.ext (congrArg (fun z : StandardDisk => (z : ℝ × ℝ)) h1)
  -- image is open by planar IoD
  have hopen : IsOpen (g' '' Set.univ) := planarIoD hBoOpen g' hg'c hg'i
  -- and it is contained in `S`, with `x` in it
  have hsub : g' '' Set.univ ⊆ S := by
    rintro _ ⟨y, -, rfl⟩
    exact (e.symm ⟨y.1, hBoSub y.2⟩).2
  have hxmem : x ∈ g' '' Set.univ := by
    refine ⟨⟨e ⟨x, hxS⟩, ?_⟩, Set.mem_univ _, ?_⟩
    · simpa [hBo] using hball
    · simp only [hg', hg]
      rw [e.symm_apply_apply]
  -- so `x ∈ interior S`, contradicting `x ∈ frontier S`
  have : x ∈ interior S := interior_maximal hsub hopen hxmem
  exact absurd this (by
    have := hxfr
    rw [frontier, Set.mem_sdiff] at this
    exact this.2)

/-- A nonempty open ball cannot sit inside a nondegenerate segment of `ℝ × ℝ`:
the segment lies on the line through `p, q`, and any vector perpendicular to
`q - p` moves off that line. -/
theorem segment_ball_not_subset {p q t : ℝ × ℝ} (hpq : p ≠ q) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball t δ ⊆ segment ℝ p q) : False := by
  set d : ℝ × ℝ := q - p with hd
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  have hd0' : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra h
    push_neg at h
    exact hd0 (Prod.ext h.1 h.2)
  have hdsq : 0 < d.1 ^ 2 + d.2 ^ 2 := by
    rcases hd0' with h | h
    · nlinarith [sq_nonneg d.2, sq_pos_of_ne_zero h]
    · nlinarith [sq_nonneg d.1, sq_pos_of_ne_zero h]
  set w : ℝ × ℝ := (-d.2, d.1) with hw
  have hwnorm : ‖w‖ = ‖d‖ := by
    simp [hw, Prod.norm_def, max_comm]
  have hw0 : w ≠ 0 := by
    intro h
    apply hd0
    rw [hw] at h
    have h1 : (-d.2, d.1) = (0, 0) := h
    have h2 : d.2 = 0 := by
      have := congrArg Prod.fst h1; simpa using this
    have h3 : d.1 = 0 := by
      have := congrArg Prod.snd h1; simpa using this
    exact Prod.ext h3 h2
  set c : ℝ := δ / (2 * (‖w‖ + 1)) with hc
  have hwpos : 0 < ‖w‖ + 1 := by positivity
  have hc0 : 0 < c := by positivity
  have hct : dist (t + c • w) t < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
    rw [hc, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0:ℝ) < 2 * (‖w‖ + 1))]
    nlinarith [mul_pos hδ (by positivity : (0:ℝ) < ‖w‖ + 2)]
  have htmem : t ∈ segment ℝ p q := hball (Metric.mem_ball_self hδ)
  have ht'mem : t + c • w ∈ segment ℝ p q := hball hct
  rw [segment_eq_image' ℝ p q] at htmem ht'mem
  obtain ⟨s₁, hs₁, hts₁⟩ := htmem
  obtain ⟨s₂, hs₂, hts₂⟩ := ht'mem
  have hkey : c • w = (s₂ - s₁) • d := by
    have : t + c • w - t = (p + s₂ • d) - (p + s₁ • d) := by rw [← hts₂, ← hts₁]
    simpa [sub_smul] using this
  have heq1 : c * w.1 = (s₂ - s₁) * d.1 := congrArg Prod.fst hkey
  have heq2 : c * w.2 = (s₂ - s₁) * d.2 := congrArg Prod.snd hkey
  rw [hw] at heq1 heq2
  simp only [Prod.fst, Prod.snd] at heq1 heq2
  have h1 : c * (-d.2) * d.2 = (s₂ - s₁) * d.1 * d.2 := by rw [heq1]
  have h2 : c * d.1 * d.1 = (s₂ - s₁) * d.2 * d.1 := by rw [heq2]
  have hpos : 0 < c * (d.1 ^ 2 + d.2 ^ 2) := mul_pos hc0 hdsq
  nlinarith [h1, h2, hpos]

/-- Every point of `T` has interior points of `T` arbitrarily nearby: push the
chart point radially inward off the boundary sphere and pull back. -/
theorem exists_interior_near {T : Set (ℝ × ℝ)} (eT : T ≃ₜ StandardDisk)
    {x : ℝ × ℝ} (hxT : x ∈ T) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ interior T, dist t x < ε := by
  set y0 : StandardDisk := eT ⟨x, hxT⟩ with hy0
  set y : ℝ × ℝ := (y0 : ℝ × ℝ) with hy
  have hynorm : ‖y‖ ≤ 1 := by
    have h2 : (y0 : ℝ × ℝ) ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := y0.2
    rwa [Metric.mem_closedBall, dist_zero_right] at h2
  have hcont : Continuous (fun z : StandardDisk => (eT.symm z : ℝ × ℝ)) :=
    continuous_subtype_val.comp eT.symm.continuous
  have hcontAt := hcont.continuousAt (x := y0)
  rw [Metric.continuousAt_iff] at hcontAt
  obtain ⟨δ, hδ0, hδ⟩ := hcontAt ε hε
  set r : ℝ := min (δ / 2) (1 / 2) with hrdef
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : (1 - r) • y ∈ StandardDisk := by
    simp only [StandardDisk, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - r)]
    nlinarith [hynorm]
  set z : StandardDisk := ⟨(1 - r) • y, hmem⟩ with hz
  have hdist_z_y0 : dist z y0 < δ := by
    show dist ((1 - r) • y) y < δ
    have hsub : (1 - r) • y - y = (-r) • y := by module
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    calc r * ‖y‖ ≤ r * 1 := by nlinarith [hynorm, hr0.le]
      _ = r := mul_one r
      _ < δ := hrδ
  have hclose : dist (eT.symm z : ℝ × ℝ) x < ε := by
    have hh := hδ hdist_z_y0
    rwa [show (eT.symm y0 : ℝ × ℝ) = x from by rw [hy0, eT.symm_apply_apply]] at hh
  refine ⟨(eT.symm z : ℝ × ℝ), ?_, hclose⟩
  have hnotfr : (eT.symm z : ℝ × ℝ) ∉ frontier T := by
    intro hfr
    have hsph := disk_chart_maps_frontier_to_sphere eT (eT.symm z).2 hfr
    have heT : eT ⟨(eT.symm z : ℝ × ℝ), (eT.symm z).2⟩ = z := by
      have hrfl : (⟨(eT.symm z : ℝ × ℝ), (eT.symm z).2⟩ : T) = eT.symm z := rfl
      rw [hrfl, eT.apply_symm_apply]
    rw [heT] at hsph
    have hz1 : ‖(z : ℝ × ℝ)‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hsph
    rw [hz] at hz1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - r)] at hz1
    nlinarith [hynorm, hr0]
  have hTmem : (eT.symm z : ℝ × ℝ) ∈ T := (eT.symm z).2
  by_contra hni
  exact hnotfr ⟨subset_closure hTmem, hni⟩

/-- Helper: a shared segment lies on the frontier of the *first* disk, using
only the *second* disk's chart to manufacture nearby interior points. -/
theorem segment_subset_frontier_aux {S T : Set (ℝ × ℝ)}
    (eT : T ≃ₜ StandardDisk) {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hInter : S ∩ T = segment ℝ p q) : segment ℝ p q ⊆ frontier S := by
  intro x hx
  by_contra hxnf
  have hxST : x ∈ S ∩ T := by rw [hInter]; exact hx
  have hxS : x ∈ S := hxST.1
  have hxT : x ∈ T := hxST.2
  have hxiS : x ∈ interior S := by
    by_contra h
    exact hxnf ⟨subset_closure hxS, h⟩
  obtain ⟨ε, hε0, hεS⟩ := Metric.isOpen_iff.mp isOpen_interior x hxiS
  have hεS' : Metric.ball x ε ⊆ S := hεS.trans interior_subset
  obtain ⟨t, htiT, htdist⟩ := exists_interior_near eT hxT hε0
  obtain ⟨δ, hδ0, hδT⟩ := Metric.isOpen_iff.mp isOpen_interior t htiT
  have hδT' : Metric.ball t δ ⊆ T := hδT.trans interior_subset
  have hεt : t ∈ Metric.ball x ε := Metric.mem_ball.mpr htdist
  obtain ⟨ε', hε'0, hε'sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball t hεt
  set δ' : ℝ := min δ ε' with hδ'def
  have hδ'0 : 0 < δ' := lt_min hδ0 hε'0
  have hballsub : Metric.ball t δ' ⊆ segment ℝ p q := by
    intro z hz
    have hzT : z ∈ T := hδT' (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hzball : z ∈ Metric.ball x ε := hε'sub (Metric.ball_subset_ball (min_le_right _ _) hz)
    have hzS : z ∈ S := hεS' hzball
    rw [← hInter]
    exact ⟨hzS, hzT⟩
  exact segment_ball_not_subset hpq hδ'0 hballsub

/-- **The shared segment of two glued disks lies on both frontiers.** -/
theorem segment_subset_frontier {S T : Set (ℝ × ℝ)} (eS : S ≃ₜ StandardDisk)
    (eT : T ≃ₜ StandardDisk) {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hInter : S ∩ T = segment ℝ p q) :
    segment ℝ p q ⊆ frontier S ∧ segment ℝ p q ⊆ frontier T :=
  ⟨segment_subset_frontier_aux eT hpq hInter,
    segment_subset_frontier_aux eS hpq (by rw [Set.inter_comm]; exact hInter)⟩

end PlanarIoD


end HomologyTower

namespace RadialBoundaryExtension

/-! Alexander extension of a boundary homeomorphism. The input is a map
of the entire unit sphere, not a disk extension. Radius is unchanged and
the inverse is the same formula applied to the inverse boundary map. -/

abbrev Sphere := Metric.sphere (0 : ℝ × ℝ) 1

theorem sphere_norm (u : Sphere) : ‖u.val‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using u.property

noncomputable def direction (x : ℝ × ℝ) (hx : x ≠ 0) : Sphere :=
  ⟨‖x‖⁻¹ • x, by
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    simp [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), hn]⟩

theorem radius_direction (x : ℝ × ℝ) (hx : x ≠ 0) :
    ‖x‖ • (direction x hx).val = x := by
  change ‖x‖ • (‖x‖⁻¹ • x) = x
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

noncomputable def extend (e : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) : ℝ × ℝ :=
  if hx : x = 0 then 0 else ‖x‖ • (e (direction x hx)).val

theorem extend_zero (e : Sphere ≃ₜ Sphere) : extend e 0 = 0 := by
  simp [extend]

theorem extend_of_ne (e : Sphere ≃ₜ Sphere) {x : ℝ × ℝ} (hx : x ≠ 0) :
    extend e x = ‖x‖ • (e (direction x hx)).val := by
  simp only [extend, dif_neg hx]

theorem extend_norm (e : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) :
    ‖extend e x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · subst x
    rw [extend_zero]
  · rw [extend_of_ne e hx, norm_smul, sphere_norm]
    simp

theorem extend_ne_zero (e : Sphere ≃ₜ Sphere) {x : ℝ × ℝ} (hx : x ≠ 0) :
    extend e x ≠ 0 := by
  intro h
  have hn := extend_norm e x
  rw [h, norm_zero] at hn
  exact hx (norm_eq_zero.mp hn.symm)

theorem direction_extend (e : Sphere ≃ₜ Sphere) {x : ℝ × ℝ} (hx : x ≠ 0) :
    direction (extend e x) (extend_ne_zero e hx) = e (direction x hx) := by
  apply Subtype.ext
  change ‖extend e x‖⁻¹ • extend e x = _
  rw [extend_norm, extend_of_ne e hx, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

theorem extend_symm_extend (e : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) :
    extend e.symm (extend e x) = x := by
  by_cases hx : x = 0
  · subst x
    rw [extend_zero, extend_zero]
  · rw [extend_of_ne e.symm (extend_ne_zero e hx), direction_extend e hx,
      e.symm_apply_apply, extend_norm, radius_direction]

theorem extend_extend_symm (e : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) :
    extend e (extend e.symm x) = x := by
  simpa only [Homeomorph.symm_symm] using extend_symm_extend e.symm x

theorem extend_injective (e : Sphere ≃ₜ Sphere) : Function.Injective (extend e) := by
  intro x y h
  have h' := congrArg (extend e.symm) h
  simpa only [extend_symm_extend] using h'

theorem extend_surjective (e : Sphere ≃ₜ Sphere) : Function.Surjective (extend e) :=
  fun x => ⟨extend e.symm x, extend_extend_symm e x⟩

theorem direction_sphere (u : Sphere) (hu : u.val ≠ 0) : direction u.val hu = u := by
  apply Subtype.ext
  change ‖u.val‖⁻¹ • u.val = u.val
  rw [sphere_norm, inv_one, one_smul]

theorem extend_on_sphere (e : Sphere ≃ₜ Sphere) (u : Sphere) :
    extend e u.val = (e u).val := by
  have hu : u.val ≠ 0 := by
    intro hz
    have hn := sphere_norm u
    rw [hz, norm_zero] at hn
    norm_num at hn
  rw [extend_of_ne e hu, direction_sphere u hu, sphere_norm, one_smul]

theorem extend_mem_disk_iff (e : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) :
    extend e x ∈ StandardDisk ↔ x ∈ StandardDisk := by
  simp only [StandardDisk, Metric.mem_closedBall, dist_zero_right, extend_norm]

theorem extend_image_disk (e : Sphere ≃ₜ Sphere) :
    extend e '' StandardDisk = StandardDisk := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (extend_mem_disk_iff e y).mpr hy
  · intro hx
    exact ⟨extend e.symm x, (extend_mem_disk_iff e.symm x).mpr hx,
      extend_extend_symm e x⟩

abbrev Punctured := {x : ℝ × ℝ // x ≠ 0}

theorem direction_continuous :
    Continuous (fun x : Punctured => direction x.val x.property) := by
  have hn : ∀ x : Punctured, ‖x.val‖ ≠ 0 :=
    fun x => norm_ne_zero_iff.mpr x.property
  have hi : Continuous (fun x : Punctured => ‖x.val‖⁻¹) :=
    (continuous_norm.comp continuous_subtype_val).inv₀ hn
  exact (hi.smul continuous_subtype_val).subtype_mk _

theorem extend_continuous_punctured (e : Sphere ≃ₜ Sphere) :
    Continuous (fun x : Punctured => extend e x.val) := by
  have hd : Continuous (fun x : Punctured => (e (direction x.val x.property)).val) :=
    continuous_subtype_val.comp (e.continuous.comp direction_continuous)
  have hc := (continuous_norm.comp (continuous_subtype_val :
    Continuous (fun x : Punctured => x.val))).smul hd
  apply hc.congr
  intro x
  exact (extend_of_ne e x.property).symm

theorem extend_continuousAt_zero (e : Sphere ≃ₜ Sphere) :
    ContinuousAt (extend e) 0 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro x hx
  simpa only [extend_zero, dist_zero_right, extend_norm] using hx

theorem extend_continuous (e : Sphere ≃ₜ Sphere) : Continuous (extend e) := by
  have hc : ContinuousOn (extend e) {x : ℝ × ℝ | x ≠ 0} :=
    continuousOn_iff_continuous_domRestrict.mpr (extend_continuous_punctured e)
  have ho : IsOpen {x : ℝ × ℝ | x ≠ 0} := isOpen_compl_singleton
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    exact extend_continuousAt_zero e
  · exact hc.continuousAt (ho.mem_nhds hx)

/-- The boundary map extends to an ambient homeomorphism fixing the origin. -/
noncomputable def ambientHomeomorph (e : Sphere ≃ₜ Sphere) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := extend e
  invFun := extend e.symm
  left_inv := extend_symm_extend e
  right_inv := extend_extend_symm e
  continuous_toFun := extend_continuous e
  continuous_invFun := extend_continuous e.symm

noncomputable def diskMap (e : Sphere ≃ₜ Sphere) (x : StandardDisk) : StandardDisk :=
  ⟨extend e x.val, (extend_mem_disk_iff e x.val).mpr x.property⟩

theorem diskMap_continuous (e : Sphere ≃ₜ Sphere) : Continuous (diskMap e) :=
  ((extend_continuous e).comp continuous_subtype_val).subtype_mk _

theorem diskMap_symm_diskMap (e : Sphere ≃ₜ Sphere) (x : StandardDisk) :
    diskMap e.symm (diskMap e x) = x := by
  apply Subtype.ext
  exact extend_symm_extend e x.val

theorem diskMap_diskMap_symm (e : Sphere ≃ₜ Sphere) (x : StandardDisk) :
    diskMap e (diskMap e.symm x) = x := by
  apply Subtype.ext
  exact extend_extend_symm e x.val

noncomputable def diskHomeomorph (e : Sphere ≃ₜ Sphere) : StandardDisk ≃ₜ StandardDisk where
  toFun := diskMap e
  invFun := diskMap e.symm
  left_inv := diskMap_symm_diskMap e
  right_inv := diskMap_diskMap_symm e
  continuous_toFun := diskMap_continuous e
  continuous_invFun := diskMap_continuous e.symm

def sphereDisk (u : Sphere) : StandardDisk :=
  ⟨u.val, by
    change dist u.val 0 ≤ 1
    rw [dist_zero_right, sphere_norm]⟩

theorem diskHomeomorph_boundary (e : Sphere ≃ₜ Sphere) (u : Sphere) :
    diskHomeomorph e (sphereDisk u) = sphereDisk (e u) := by
  apply Subtype.ext
  exact extend_on_sphere e u

theorem diskHomeomorph_preserves_norm (e : Sphere ≃ₜ Sphere) (x : StandardDisk) :
    ‖(diskHomeomorph e x).val‖ = ‖x.val‖ := extend_norm e x.val

theorem diskHomeomorph_preserves_boundary (e : Sphere ≃ₜ Sphere) (x : StandardDisk) :
    diskHomeomorph e x ∈ standardBoundary ↔ x ∈ standardBoundary := by
  change ‖(diskHomeomorph e x).val‖ = 1 ↔ ‖x.val‖ = 1
  rw [diskHomeomorph_preserves_norm]

theorem extend_comp (e f : Sphere ≃ₜ Sphere) (x : ℝ × ℝ) :
    extend (e.trans f) x = extend f (extend e x) := by
  by_cases hx : x = 0
  · subst x
    rw [extend_zero, extend_zero, extend_zero]
  · rw [extend_of_ne (e.trans f) hx, extend_of_ne f (extend_ne_zero e hx),
      direction_extend e hx, extend_norm]
    rfl

theorem extend_identity (x : ℝ × ℝ) : extend (Homeomorph.refl Sphere) x = x := by
  by_cases hx : x = 0
  · subst x
    exact extend_zero _
  · rw [extend_of_ne _ hx]
    exact radius_direction x hx

end RadialBoundaryExtension

namespace AlignedDiskCharts

open RadialBoundaryExtension

noncomputable def seamPoint (t : UnitInterval) : StandardDisk :=
  ⟨(0, 2 * t.val - 1), by
    apply (HalfDiskCoordinates.disk_bounds _).mpr
    exact ⟨by norm_num, ⟨by dsimp; linarith [t.property.1],
      by dsimp; linarith [t.property.2]⟩⟩⟩

noncomputable def edgePoint (t : UnitInterval) : Sphere :=
  ⟨(1, 2 * t.val - 1), by
    have h : |2 * t.val - 1| ≤ 1 := abs_le.mpr
      ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    simp only [Metric.mem_sphere, dist_zero_right, Prod.norm_mk,
      Real.norm_eq_abs, abs_one, max_eq_left h]⟩

theorem seamPoint_mem (t : UnitInterval) : seamPoint t ∈ diskSeam := rfl

theorem seamPoint_range : Set.range seamPoint = diskSeam := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact seamPoint_mem t
  · intro hx
    have hb := (HalfDiskCoordinates.disk_bounds x.val).mp x.property
    let t : UnitInterval := ⟨(x.val.2 + 1) / 2,
      ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
    refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact (show x.val.1 = 0 from hx).symm
    · change 2 * ((x.val.2 + 1) / 2) - 1 = x.val.2
      ring

theorem expandLeft_seamPoint (t : UnitInterval) :
    HalfDiskCoordinates.expandLeft (seamPoint t) = sphereDisk (edgePoint t) := by
  apply Subtype.ext
  simp [HalfDiskCoordinates.expandLeft, seamPoint, sphereDisk, edgePoint]

theorem reflect_seamPoint (t : UnitInterval) :
    HalfDiskCoordinates.reflect (seamPoint t) = seamPoint t := by
  apply Subtype.ext
  simp [HalfDiskCoordinates.reflect, seamPoint]

noncomputable def rechart {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : S ≃ₜ StandardDisk :=
  e.trans (diskHomeomorph b).symm

noncomputable def left {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : StandardDisk → ℝ × ℝ :=
  HalfDiskCoordinates.leftMap (rechart e b)

noncomputable def right {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : StandardDisk → ℝ × ℝ :=
  HalfDiskCoordinates.rightMap (rechart e b)

theorem left_continuous {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : Continuous (left e b) :=
  HalfDiskCoordinates.leftMap_continuous (rechart e b)

theorem right_continuous {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : Continuous (right e b) :=
  HalfDiskCoordinates.rightMap_continuous (rechart e b)

theorem left_injective {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : InjOn (left e b) diskLeft :=
  HalfDiskCoordinates.leftMap_injective (rechart e b)

theorem right_injective {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : InjOn (right e b) diskRight :=
  HalfDiskCoordinates.rightMap_injective (rechart e b)

theorem left_image {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : left e b '' diskLeft = S :=
  HalfDiskCoordinates.leftMap_image (rechart e b)

theorem right_image {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) : right e b '' diskRight = S :=
  HalfDiskCoordinates.rightMap_image (rechart e b)

theorem left_seamPoint {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) (t : UnitInterval) :
    left e b (seamPoint t) = (e.symm (sphereDisk (b (edgePoint t)))).val := by
  change (e.symm (diskHomeomorph b
    (HalfDiskCoordinates.expandLeft (seamPoint t)))).val = _
  rw [expandLeft_seamPoint, diskHomeomorph_boundary]

theorem right_seamPoint {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere) (t : UnitInterval) :
    right e b (seamPoint t) = (e.symm (sphereDisk (b (edgePoint t)))).val := by
  change left e b (HalfDiskCoordinates.reflect (seamPoint t)) = _
  rw [reflect_seamPoint, left_seamPoint]

theorem left_seam_value {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (b : Sphere ≃ₜ Sphere)
    (hb : ∀ t, sphereDisk (b (edgePoint t)) = SegmentParametrization.chartParam e hS t)
    (t : UnitInterval) : left e b (seamPoint t) = SegmentParametrization.point p q t := by
  rw [left_seamPoint, hb]
  simp [SegmentParametrization.chartParam, SegmentParametrization.intoSet]

theorem right_seam_value {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (b : Sphere ≃ₜ Sphere)
    (hb : ∀ t, sphereDisk (b (edgePoint t)) = SegmentParametrization.chartParam e hS t)
    (t : UnitInterval) : right e b (seamPoint t) = SegmentParametrization.point p q t := by
  rw [right_seamPoint, hb]
  simp [SegmentParametrization.chartParam, SegmentParametrization.intoSet]

theorem left_seam_image {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S) (b : Sphere ≃ₜ Sphere)
    (hb : ∀ t, sphereDisk (b (edgePoint t)) = SegmentParametrization.chartParam e hS t) :
    left e b '' diskSeam = segment ℝ p q := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := seamPoint_range.symm ▸ hx
    rw [left_seam_value e hS b hb]
    exact SegmentParametrization.point_mem p q t
  · intro hz
    obtain ⟨t, ht⟩ := (SegmentParametrization.point_range p q).symm ▸ hz
    exact ⟨seamPoint t, seamPoint_mem t, (left_seam_value e hS b hb t).trans ht⟩

theorem maps_agree {p q : ℝ × ℝ} {S T : Set (ℝ × ℝ)}
    (eS : S ≃ₜ StandardDisk) (eT : T ≃ₜ StandardDisk)
    (hS : segment ℝ p q ⊆ S) (hT : segment ℝ p q ⊆ T)
    (bS bT : Sphere ≃ₜ Sphere)
    (hbS : ∀ t, sphereDisk (bS (edgePoint t)) = SegmentParametrization.chartParam eS hS t)
    (hbT : ∀ t, sphereDisk (bT (edgePoint t)) = SegmentParametrization.chartParam eT hT t) :
    EqOn (left eS bS) (right eT bT) diskSeam := by
  intro x hx
  obtain ⟨t, rfl⟩ := seamPoint_range.symm ▸ hx
  rw [left_seam_value eS hS bS hbS, right_seam_value eT hT bT hbT]

/-- All chart, image, and collision proofs are constructed here from the
boundary maps and their prescribed values on the standard edge. -/
noncomputable def attachingCharts (r : BoundaryArcRequest)
    (eS : r.S ≃ₜ StandardDisk) (eT : r.T ≃ₜ StandardDisk)
    (bS bT : Sphere ≃ₜ Sphere)
    (hbS : ∀ t, sphereDisk (bS (edgePoint t)) = SegmentParametrization.chartParam
      eS (SegmentParametrization.segment_subset_left r) t)
    (hbT : ∀ t, sphereDisk (bT (edgePoint t)) = SegmentParametrization.chartParam
      eT (SegmentParametrization.segment_subset_right r) t) : AttachingCharts r.S r.T :=
  attachingChartsOfSeamImage (left eS bS) (right eT bT)
    (left_continuous eS bS).continuousOn (right_continuous eT bT).continuousOn
    (left_injective eS bS) (right_injective eT bT)
    (maps_agree eS eT (SegmentParametrization.segment_subset_left r)
      (SegmentParametrization.segment_subset_right r) bS bT hbS hbT)
    (left_image eS bS) (right_image eT bT)
    ((left_seam_image eS (SegmentParametrization.segment_subset_left r) bS hbS).trans
      r.sharedSegment.symm)

noncomputable def gluedHomeomorph (r : BoundaryArcRequest)
    (eS : r.S ≃ₜ StandardDisk) (eT : r.T ≃ₜ StandardDisk)
    (bS bT : Sphere ≃ₜ Sphere)
    (hbS : ∀ t, sphereDisk (bS (edgePoint t)) = SegmentParametrization.chartParam
      eS (SegmentParametrization.segment_subset_left r) t)
    (hbT : ∀ t, sphereDisk (bT (edgePoint t)) = SegmentParametrization.chartParam
      eT (SegmentParametrization.segment_subset_right r) t) :
    (r.S ∪ r.T : Set (ℝ × ℝ)) ≃ₜ StandardDisk :=
  (attachingCharts r eS eT bS bT hbS hbT).homeomorph

/-- Inverse-coordinate observation of the normalized left chart on the seam. -/
theorem left_coordinate_on_seam (r : BoundaryArcRequest)
    (e : r.S ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere)
    (hb : ∀ t, sphereDisk (b (edgePoint t)) = SegmentParametrization.chartParam
      e (SegmentParametrization.segment_subset_left r) t) (t : UnitInterval) :
    SegmentParametrization.coordinate r.p r.q (left e b (seamPoint t)) = t.val := by
  rw [left_seam_value e (SegmentParametrization.segment_subset_left r) b hb]
  exact SegmentParametrization.coordinate_point r.p_ne_q t

theorem right_coordinate_on_seam (r : BoundaryArcRequest)
    (e : r.T ≃ₜ StandardDisk) (b : Sphere ≃ₜ Sphere)
    (hb : ∀ t, sphereDisk (b (edgePoint t)) = SegmentParametrization.chartParam
      e (SegmentParametrization.segment_subset_right r) t) (t : UnitInterval) :
    SegmentParametrization.coordinate r.p r.q (right e b (seamPoint t)) = t.val := by
  rw [right_seam_value e (SegmentParametrization.segment_subset_right r) b hb]
  exact SegmentParametrization.coordinate_point r.p_ne_q t

/-- A collision of normalized charts has one and the same interval parameter. -/
theorem collision_parameter (r : BoundaryArcRequest)
    (eS : r.S ≃ₜ StandardDisk) (eT : r.T ≃ₜ StandardDisk)
    (bS bT : Sphere ≃ₜ Sphere)
    (hbS : ∀ t, sphereDisk (bS (edgePoint t)) = SegmentParametrization.chartParam
      eS (SegmentParametrization.segment_subset_left r) t)
    (hbT : ∀ t, sphereDisk (bT (edgePoint t)) = SegmentParametrization.chartParam
      eT (SegmentParametrization.segment_subset_right r) t)
    (x : StandardDisk) (hx : x ∈ diskLeft)
    (y : StandardDisk) (hy : y ∈ diskRight)
    (hxy : left eS bS x = right eT bT y) :
    ∃ t : UnitInterval, x = seamPoint t ∧ y = seamPoint t := by
  let c := attachingCharts r eS eT bS bT hbS hbT
  have heq : x = y := c.cross x hx y hy hxy
  have hxseam : x ∈ diskSeam := by
    rw [← disk_halves_intersection]
    exact ⟨hx, heq.symm ▸ hy⟩
  obtain ⟨t, ht⟩ := seamPoint_range.symm ▸ hxseam
  exact ⟨t, ht.symm, heq.symm.trans ht.symm⟩

end AlignedDiskCharts

namespace IntervalArcExtension

/-! A parametrized interval in a punctured boundary circle is a monotone
interval in a real coordinate chart. Extend that parametrization to the
whole real line using translations outside the interval. -/

def zero : UnitInterval := ⟨0, by norm_num⟩
def one : UnitInterval := ⟨1, by norm_num⟩

noncomputable def clamp (x : ℝ) : UnitInterval :=
  ⟨max 0 (min 1 x), ⟨le_max_left _ _,
    max_le (by norm_num) (min_le_left _ _)⟩⟩

theorem clamp_monotone : Monotone clamp := by
  intro x y h
  change max 0 (min 1 x) ≤ max 0 (min 1 y)
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_continuous : Continuous clamp := by
  apply Continuous.subtype_mk
  change Continuous (fun x : ℝ => max 0 (min 1 x))
  fun_prop

theorem clamp_unit (t : UnitInterval) : clamp t.val = t := by
  apply Subtype.ext
  simp only [clamp, min_eq_right t.property.2, max_eq_right t.property.1]

theorem clamp_of_nonpos {x : ℝ} (hx : x ≤ 0) : clamp x = zero := by
  apply Subtype.ext
  have hx1 : x ≤ 1 := hx.trans (by norm_num)
  simp [clamp, zero, min_eq_right hx1, max_eq_left hx]

theorem clamp_of_one_le {x : ℝ} (hx : 1 ≤ x) : clamp x = one := by
  apply Subtype.ext
  simp [clamp, one, min_eq_left hx]

noncomputable def tail (x : ℝ) : ℝ := min x 0 + max (x - 1) 0

theorem tail_monotone : Monotone tail := by
  intro x y h
  exact add_le_add (min_le_min h le_rfl)
    (max_le_max (sub_le_sub_right h 1) le_rfl)

theorem clamp_add_tail (x : ℝ) : (clamp x).val + tail x = x := by
  by_cases hx : x ≤ 0
  · rw [clamp_of_nonpos hx]
    have hx1 : x - 1 ≤ 0 := by linarith
    simp [zero, tail, min_eq_left hx, max_eq_right hx1]
  · have hx0 : 0 ≤ x := (lt_of_not_ge hx).le
    by_cases hx1 : 1 ≤ x
    · rw [clamp_of_one_le hx1]
      have hx2 : 0 ≤ x - 1 := by linarith
      simp [one, tail, min_eq_right hx0, max_eq_left hx2]
    · have hx2 : x ≤ 1 := (lt_of_not_ge hx1).le
      have hx3 : x - 1 ≤ 0 := by linarith
      simp [clamp, tail, min_eq_right hx2, max_eq_right hx0,
        min_eq_right hx0, max_eq_right hx3]

noncomputable def extend (f : UnitInterval → ℝ) (x : ℝ) : ℝ :=
  f (clamp x) + tail x

theorem extend_unit (f : UnitInterval → ℝ) (t : UnitInterval) :
    extend f t.val = f t := by
  have ht : tail t.val = 0 := by
    have h := clamp_add_tail t.val
    rw [clamp_unit] at h
    linarith
  simp only [extend, clamp_unit, ht, add_zero]

theorem extend_nonpos (f : UnitInterval → ℝ) {x : ℝ} (hx : x ≤ 0) :
    extend f x = f zero + x := by
  have ht := clamp_add_tail x
  rw [clamp_of_nonpos hx] at ht
  have htail : tail x = x := by simpa [zero] using ht
  simp only [extend, clamp_of_nonpos hx, htail]

theorem extend_one_le (f : UnitInterval → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    extend f x = f one + x - 1 := by
  have ht := clamp_add_tail x
  rw [clamp_of_one_le hx] at ht
  change 1 + tail x = x at ht
  rw [extend, clamp_of_one_le hx]
  linarith

theorem extend_continuous {f : UnitInterval → ℝ} (hf : Continuous f) :
    Continuous (extend f) := by
  have ht : Continuous tail := by unfold tail; fun_prop
  exact (hf.comp clamp_continuous).add ht

theorem extend_strictMono {f : UnitInterval → ℝ} (hf : StrictMono f) :
    StrictMono (extend f) := by
  intro x y hxy
  have hc := clamp_monotone hxy.le
  have ht := tail_monotone hxy.le
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact add_lt_add_of_lt_of_le (hf hlt) ht
  · have hfc : f (clamp x) = f (clamp y) := congrArg f heq
    have hcv : (clamp x).val = (clamp y).val := congrArg Subtype.val heq
    have hx := clamp_add_tail x
    have hy := clamp_add_tail y
    change f (clamp x) + tail x < f (clamp y) + tail y
    linarith

theorem extend_surjective {f : UnitInterval → ℝ} (hf : Continuous f)
    (hm : StrictMono f) : Function.Surjective (extend f) := by
  intro y
  by_cases h₀ : y ≤ f zero
  · refine ⟨y - f zero, ?_⟩
    rw [extend_nonpos f (sub_nonpos.mpr h₀)]
    ring
  · by_cases h₁ : f one ≤ y
    · refine ⟨y - f one + 1, ?_⟩
      rw [extend_one_le f (by linarith)]
      ring
    · have hy : y ∈ Set.Icc (f zero) (f one) :=
        ⟨(lt_of_not_ge h₀).le, (lt_of_not_ge h₁).le⟩
      have h01 : zero ≤ one := by change (0 : ℝ) ≤ 1; norm_num
      obtain ⟨t, _, ht⟩ := intermediate_value_Icc h01 hf.continuousOn hy
      exact ⟨t.val, (extend_unit f t).trans ht⟩

/-- The extension is a homeomorphism, not just a sampled affine payload. -/
noncomputable def orderExtension (f : UnitInterval → ℝ)
    (hf : Continuous f) (hm : StrictMono f) : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective (extend f)
    ⟨(extend_strictMono hm).injective, extend_surjective hf hm⟩
  map_rel_iff' := by
    intro x y
    exact (extend_strictMono hm).le_iff_le

noncomputable def homeomorph (f : UnitInterval → ℝ)
    (hf : Continuous f) (hm : StrictMono f) : ℝ ≃ₜ ℝ :=
  (orderExtension f hf hm).toHomeomorph

theorem homeomorph_unit (f : UnitInterval → ℝ)
    (hf : Continuous f) (hm : StrictMono f) (t : UnitInterval) :
    homeomorph f hf hm t.val = f t := extend_unit f t

/-- Compactification produces an actual circle map fixing the puncture. -/
noncomputable def compactified (f : UnitInterval → ℝ)
    (hf : Continuous f) (hm : StrictMono f) : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  (homeomorph f hf hm).onePointCongr

theorem compactified_unit (f : UnitInterval → ℝ)
    (hf : Continuous f) (hm : StrictMono f) (t : UnitInterval) :
    compactified f hf hm (t.val : OnePoint ℝ) = (f t : OnePoint ℝ) := by
  change ((homeomorph f hf hm t.val : ℝ) : OnePoint ℝ) = _
  rw [homeomorph_unit]

def reflection : ℝ ≃ₜ ℝ where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- Orientation is deduced from continuity and injectivity of the given
interval map. No extension or monotonicity witness is an input. -/
noncomputable def lineHomeomorph (f : UnitInterval → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) : ℝ ≃ₜ ℝ := by
  classical
  by_cases hm : StrictMono f
  · exact homeomorph f hf hm
  · have ha : StrictAnti f := (hf.strictMono_of_inj hi).resolve_left hm
    have hn : StrictMono (fun t => -f t) := by
      intro s t hst
      exact neg_lt_neg (ha hst)
    exact (homeomorph (fun t => -f t) hf.neg hn).trans reflection

theorem lineHomeomorph_unit (f : UnitInterval → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) (t : UnitInterval) :
    lineHomeomorph f hf hi t.val = f t := by
  classical
  unfold lineHomeomorph
  split_ifs with hm
  · exact homeomorph_unit f hf hm t
  · have hn : StrictMono (fun s => -f s) := fun s u hsu =>
      neg_lt_neg (((hf.strictMono_of_inj hi).resolve_left hm) hsu)
    show (Homeomorph.trans (homeomorph (fun s => -f s) hf.neg hn) reflection) t.val = f t
    rw [Homeomorph.trans_apply, homeomorph_unit]
    show -(-f t) = f t
    rw [neg_neg]

noncomputable def circleHomeomorph (f : UnitInterval → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) : OnePoint ℝ ≃ₜ OnePoint ℝ :=
  (lineHomeomorph f hf hi).onePointCongr

theorem circleHomeomorph_unit (f : UnitInterval → ℝ)
    (hf : Continuous f) (hi : Function.Injective f) (t : UnitInterval) :
    circleHomeomorph f hf hi (t.val : OnePoint ℝ) = (f t : OnePoint ℝ) := by
  change ((lineHomeomorph f hf hi t.val : ℝ) : OnePoint ℝ) = _
  rw [lineHomeomorph_unit]

/-- Construct the map between two boundary circles in puncture coordinates.
Each coordinate function comes from its given arc, not from a requested
disk-gluing conclusion. The compactified extensions handle the rest of the
circle, including the puncture. -/
noncomputable def matchArcs
    (c₀ c₁ : RadialBoundaryExtension.Sphere ≃ₜ OnePoint ℝ)
    (f₀ f₁ : UnitInterval → ℝ)
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (hi₀ : Function.Injective f₀) (hi₁ : Function.Injective f₁) :
    RadialBoundaryExtension.Sphere ≃ₜ RadialBoundaryExtension.Sphere :=
  ((c₀.trans (circleHomeomorph f₀ hc₀ hi₀).symm).trans
    (circleHomeomorph f₁ hc₁ hi₁)).trans c₁.symm

theorem matchArcs_apply
    (c₀ c₁ : RadialBoundaryExtension.Sphere ≃ₜ OnePoint ℝ)
    (a₀ a₁ : UnitInterval → RadialBoundaryExtension.Sphere)
    (f₀ f₁ : UnitInterval → ℝ)
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (hi₀ : Function.Injective f₀) (hi₁ : Function.Injective f₁)
    (h₀ : ∀ t, c₀ (a₀ t) = (f₀ t : OnePoint ℝ))
    (h₁ : ∀ t, c₁ (a₁ t) = (f₁ t : OnePoint ℝ)) (t : UnitInterval) :
    matchArcs c₀ c₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁ (a₀ t) = a₁ t := by
  apply c₁.injective
  change c₁ (c₁.symm (circleHomeomorph f₁ hc₁ hi₁
    ((circleHomeomorph f₀ hc₀ hi₀).symm (c₀ (a₀ t))))) = c₁ (a₁ t)
  rw [c₁.apply_symm_apply, h₀,
    ← circleHomeomorph_unit f₀ hc₀ hi₀ t,
    (circleHomeomorph f₀ hc₀ hi₀).symm_apply_apply,
    circleHomeomorph_unit, h₁]

theorem matchArcs_range
    (c₀ c₁ : RadialBoundaryExtension.Sphere ≃ₜ OnePoint ℝ)
    (a₀ a₁ : UnitInterval → RadialBoundaryExtension.Sphere)
    (f₀ f₁ : UnitInterval → ℝ)
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (hi₀ : Function.Injective f₀) (hi₁ : Function.Injective f₁)
    (h₀ : ∀ t, c₀ (a₀ t) = (f₀ t : OnePoint ℝ))
    (h₁ : ∀ t, c₁ (a₁ t) = (f₁ t : OnePoint ℝ)) :
    matchArcs c₀ c₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁ '' Set.range a₀ = Set.range a₁ := by
  ext z
  constructor
  · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (matchArcs_apply c₀ c₁ a₀ a₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁ h₀ h₁ t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨a₀ t, ⟨t, rfl⟩,
      matchArcs_apply c₀ c₁ a₀ a₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁ h₀ h₁ t⟩

/-- Extend the matched boundary map across the whole disk by the explicit
radial formula. Every prescribed arc point is retained exactly. -/
theorem matched_disk_boundary
    (c₀ c₁ : RadialBoundaryExtension.Sphere ≃ₜ OnePoint ℝ)
    (a₀ a₁ : UnitInterval → RadialBoundaryExtension.Sphere)
    (f₀ f₁ : UnitInterval → ℝ)
    (hc₀ : Continuous f₀) (hc₁ : Continuous f₁)
    (hi₀ : Function.Injective f₀) (hi₁ : Function.Injective f₁)
    (h₀ : ∀ t, c₀ (a₀ t) = (f₀ t : OnePoint ℝ))
    (h₁ : ∀ t, c₁ (a₁ t) = (f₁ t : OnePoint ℝ)) (t : UnitInterval) :
    RadialBoundaryExtension.diskHomeomorph
      (matchArcs c₀ c₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁)
      (RadialBoundaryExtension.sphereDisk (a₀ t)) =
      RadialBoundaryExtension.sphereDisk (a₁ t) := by
  rw [RadialBoundaryExtension.diskHomeomorph_boundary,
    matchArcs_apply c₀ c₁ a₀ a₁ f₀ f₁ hc₀ hc₁ hi₀ hi₁ h₀ h₁]

end IntervalArcExtension

/-!
## Standalone constructive Schoenflies implementation boundary

This is the single entry lemma for the second implementation.  The
downstream object is built entirely from an explicit `AttachingCharts` value:
`pasteDiskCharts` supplies the map, `pasteDiskCharts_continuous` supplies
continuity, `pasteDiskCharts_injective` supplies injectivity, and compactness
turns the resulting continuous bijection into a homeomorphism.  A separate
implementation can therefore replace the current ear engine by a computable
polygonal engine and hand this lemma its own chart certificate.

The classical core remains an abstract proposition elsewhere: it may assert
that a certificate exists, but it does not select one here.  This lemma takes
the certificate itself, so no `Classical.choice` occurs in the map-producing
path.  All maps consumed by set-level homology reduce to the supplied chart
data.
-/
theorem standalone_constructive_schoenflies
    {S T : Set (ℝ × ℝ)}
    (charts : AttachingCharts S T) :
    Nonempty ((S ∪ T : Set (ℝ × ℝ)) ≃ₜ StandardDisk) := by
  exact ⟨charts.homeomorph⟩

/-! ## Closing `gluedDisksAreDisk_holds`

/-! **Plain-language purpose of this block.**
This block makes precise the picture of gluing disks along boundary arcs. Lean needs explicit maps
and proofs that the shared seam is respected, interiors do not collide incorrectly, and the
resulting space is homeomorphic to a closed disk.
-/

Everything above (`segment_subset_frontier`, `AlignedDiskCharts`, `IntervalArcExtension`)
is assembled here. The remaining ingredient is a family of punctured charts
`Sphere ≃ₜ OnePoint ℝ`, one avoiding *any* prescribed point of the boundary square
`RadialBoundaryExtension.Sphere`, built by transporting a single fixed rational
(stereographic) chart of the *round* circle `Sph 1` along
`NormSphereTransport.circleSquare` (the radial homeomorphism between the Euclidean
and `sup`-norm unit circles already used throughout `PlanarIoD`). -/

namespace ExplicitCircleChart

open RadialBoundaryExtension IntervalArcExtension OnePoint

/-! ### A rotation of the Euclidean plane sending a prescribed unit vector to `e₀`. -/

noncomputable def rotate (v u : ES 2) : ES 2 :=
  WithLp.toLp 2 ![u 0 * v 0 + u 1 * v 1, u 1 * v 0 - u 0 * v 1]

noncomputable def rotateInv (v u : ES 2) : ES 2 :=
  WithLp.toLp 2 ![u 0 * v 0 - u 1 * v 1, u 0 * v 1 + u 1 * v 0]

theorem rotate_continuous (v : ES 2) : Continuous (rotate v) := by
  unfold rotate; fun_prop

theorem rotateInv_continuous (v : ES 2) : Continuous (rotateInv v) := by
  unfold rotateInv; fun_prop

theorem rotate_rotateInv (v : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (u : ES 2) :
    rotate v (rotateInv v u) = u := by
  ext i
  fin_cases i
  · show (u 0 * v 0 - u 1 * v 1) * v 0 + (u 0 * v 1 + u 1 * v 0) * v 1 = u 0
    linear_combination u 0 * hv
  · show (u 0 * v 1 + u 1 * v 0) * v 0 - (u 0 * v 0 - u 1 * v 1) * v 1 = u 1
    linear_combination u 1 * hv

theorem rotateInv_rotate (v : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (u : ES 2) :
    rotateInv v (rotate v u) = u := by
  ext i
  fin_cases i
  · show (u 0 * v 0 + u 1 * v 1) * v 0 - (u 1 * v 0 - u 0 * v 1) * v 1 = u 0
    linear_combination u 0 * hv
  · show (u 0 * v 0 + u 1 * v 1) * v 1 + (u 1 * v 0 - u 0 * v 1) * v 0 = u 1
    linear_combination u 1 * hv

noncomputable def rotateHomeo (v : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) : ES 2 ≃ₜ ES 2 where
  toFun := rotate v
  invFun := rotateInv v
  left_inv := rotateInv_rotate v hv
  right_inv := rotate_rotateInv v hv
  continuous_toFun := rotate_continuous v
  continuous_invFun := rotateInv_continuous v

theorem rotate_norm_sq (v u : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    (rotate v u) 0 ^ 2 + (rotate v u) 1 ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  show (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 1 * v 0 - u 0 * v 1) ^ 2 = u 0 ^ 2 + u 1 ^ 2
  nlinarith [hv]

theorem single_zero_apply : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ES 2) 0 = 1 := by
  simp [EuclideanSpace.single_apply]

theorem single_zero_apply_one : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ES 2) 1 = 0 := by
  simp [EuclideanSpace.single_apply]

theorem rotate_apply_self (v : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) :
    rotate v v = EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i
  · show v 0 * v 0 + v 1 * v 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ES 2) 0
    simp only [EuclideanSpace.single_apply]
    norm_num
    nlinarith [hv]
  · show v 1 * v 0 - v 0 * v 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ES 2) 1
    simp only [EuclideanSpace.single_apply]
    norm_num
    ring

theorem sph1_coord (u : ↥(Sph 1)) : (u : ES 2) 0 ^ 2 + (u : ES 2) 1 ^ 2 = 1 := by
  have h := u.2
  change (u : ES 2) ∈ Metric.sphere (0 : ES 2) 1 at h
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one] at h
  simpa [Fin.sum_univ_two] using h

noncomputable def polePoint : ↥(Sph 1) :=
  ⟨EuclideanSpace.single 0 1, by
    show EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.sphere (0 : ES 2) 1
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    simp [Fin.sum_univ_two, EuclideanSpace.single_apply]⟩

theorem rotate_mem_sph1_iff (v : ES 2) (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (x : ES 2) :
    x ∈ Sph 1 ↔ rotate v x ∈ Sph 1 := by
  have hx' : x ∈ Sph 1 ↔ x 0 ^ 2 + x 1 ^ 2 = 1 := by
    show x ∈ Metric.sphere (0 : ES 2) 1 ↔ _
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    simp [Fin.sum_univ_two]
  have hy' : rotate v x ∈ Sph 1 ↔ (rotate v x) 0 ^ 2 + (rotate v x) 1 ^ 2 = 1 := by
    show rotate v x ∈ Metric.sphere (0 : ES 2) 1 ↔ _
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    simp [Fin.sum_univ_two]
  rw [hx', hy', rotate_norm_sq v x hv]

noncomputable def rotateSphereHomeo (v : ↥(Sph 1)) : ↥(Sph 1) ≃ₜ ↥(Sph 1) :=
  (rotateHomeo (v : ES 2) (sph1_coord v)).subtype
    (p := fun x => x ∈ Sph 1) (q := fun x => x ∈ Sph 1)
    (fun x => rotate_mem_sph1_iff (v : ES 2) (sph1_coord v) x)

theorem rotateSphereHomeo_self (v : ↥(Sph 1)) :
    (rotateSphereHomeo v v : ES 2) = EuclideanSpace.single 0 1 :=
  rotate_apply_self (v : ES 2) (sph1_coord v)

/-! ### A single fixed rational chart of `Sph 1`, punctured at `EuclideanSpace.single 0 1`. -/

noncomputable def stereoPoint (t : ℝ) : ES 2 :=
  WithLp.toLp 2 ![(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)]

theorem stereoPoint_zero (t : ℝ) : (stereoPoint t) 0 = (t ^ 2 - 1) / (t ^ 2 + 1) := rfl
theorem stereoPoint_one (t : ℝ) : (stereoPoint t) 1 = 2 * t / (t ^ 2 + 1) := rfl

theorem stereoPoint_mem (t : ℝ) : stereoPoint t ∈ Sph 1 := by
  show stereoPoint t ∈ Metric.sphere (0 : ES 2) 1
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
  show ∑ i, (stereoPoint t) i ^ 2 = 1 ^ 2
  simp only [Fin.sum_univ_two, stereoPoint_zero, stereoPoint_one]
  have ht : ((t : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem stereoPoint_ne_pole (t : ℝ) : (stereoPoint t) 0 ≠ 1 := by
  rw [stereoPoint_zero]
  intro h
  rw [div_eq_one_iff_eq (by positivity)] at h
  linarith

theorem stereoPoint_continuous : Continuous stereoPoint := by
  unfold stereoPoint; fun_prop (disch := intros; positivity)

theorem stereoPoint_injective : Function.Injective stereoPoint := by
  intro s t hst
  have h2 : (2 * s / (s ^ 2 + 1) : ℝ) = 2 * t / (t ^ 2 + 1) := by
    have := congrArg (fun z : ES 2 => z 1) hst
    simpa [stereoPoint_one] using this
  have h1 : ((s ^ 2 - 1) / (s ^ 2 + 1) : ℝ) = (t ^ 2 - 1) / (t ^ 2 + 1) := by
    have := congrArg (fun z : ES 2 => z 0) hst
    simpa [stereoPoint_zero] using this
  have hs : (0 : ℝ) < s ^ 2 + 1 := by positivity
  have ht : (0 : ℝ) < t ^ 2 + 1 := by positivity
  rw [div_eq_div_iff (ne_of_gt hs) (ne_of_gt ht)] at h1 h2
  nlinarith [sq_nonneg (s - t), sq_nonneg (s + t), sq_nonneg (s * t - 1)]

noncomputable def stereoCoord (u : ES 2) : ℝ := u 1 / (1 - u 0)

theorem stereoCoord_stereoPoint (t : ℝ) : stereoCoord (stereoPoint t) = t := by
  have ht : ((t : ℝ) ^ 2 + 1) ≠ 0 := by positivity
  show (stereoPoint t) 1 / (1 - (stereoPoint t) 0) = t
  rw [stereoPoint_zero, stereoPoint_one]
  field_simp
  ring

/-- The stereographic parametrization is a genuine homeomorphism onto the sphere
minus its pole: this is the tool that lets us obtain an embedding
`ℝ ↪ Sph 1` (hence, after `OnePoint.equivOfIsEmbeddingOfRangeEq`, a chart of the
whole circle punctured exactly at the pole). -/
def sphMinusPole : Set (↥(Sph 1)) := {u | (u : ES 2) ≠ EuclideanSpace.single 0 1}

theorem stereoPoint_stereoCoord {u : ES 2} (hu : u 0 ^ 2 + u 1 ^ 2 = 1) (hu1 : u 0 ≠ 1) :
    stereoPoint (stereoCoord u) = u := by
  set t := stereoCoord u with ht
  have hx1 : (1 : ℝ) - u 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have hu1sq : u 1 ^ 2 = 1 - u 0 ^ 2 := by nlinarith [hu]
  have hden : t ^ 2 + 1 = 2 / (1 - u 0) := by
    show (u 1 / (1 - u 0)) ^ 2 + 1 = 2 / (1 - u 0)
    rw [div_pow, hu1sq]
    field_simp
    nlinarith [hu]
  ext i
  fin_cases i
  · show stereoPoint t 0 = u 0
    rw [stereoPoint_zero]
    have hne2 : ((t : ℝ) ^ 2 + 1) ≠ 0 := by positivity
    have ht2 : t ^ 2 - 1 = 2 / (1 - u 0) - 2 := by rw [← hden]; ring
    rw [div_eq_iff hne2, hden, ht2]
    field_simp
    ring
  · show stereoPoint t 1 = u 1
    rw [stereoPoint_one, hden, ht]
    show 2 * (u 1 / (1 - u 0)) / (2 / (1 - u 0)) = u 1
    field_simp

theorem sph1_zero_of_ne_pole {v : ES 2} (hv : v 0 ^ 2 + v 1 ^ 2 = 1) (h0 : v 0 = 1) :
    v = EuclideanSpace.single 0 1 := by
  have h1sq : v 1 ^ 2 = 0 := by nlinarith [hv, h0]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 1), h1sq]
  ext i
  fin_cases i
  · exact h0
  · show v 1 = (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : ES 2) 1
    rw [h1, single_zero_apply_one]

theorem stereoPoint_mem_sphMinusPole (t : ℝ) :
    (⟨stereoPoint t, stereoPoint_mem t⟩ : ↥(Sph 1)) ∈ sphMinusPole := by
  intro h
  exact stereoPoint_ne_pole t (by
    have := congrArg (fun z : ES 2 => z 0) h
    simpa using this)

noncomputable def sphMinusPoleHomeo : ℝ ≃ₜ ↥sphMinusPole where
  toFun t := ⟨⟨stereoPoint t, stereoPoint_mem t⟩, stereoPoint_mem_sphMinusPole t⟩
  invFun u := stereoCoord ((u : ↥(Sph 1)) : ES 2)
  left_inv t := stereoCoord_stereoPoint t
  right_inv u := by
    have hne : ((u : ↥(Sph 1)) : ES 2) 0 ≠ 1 := by
      intro h0
      exact u.2 (sph1_zero_of_ne_pole (sph1_coord (u : ↥(Sph 1))) h0)
    apply Subtype.ext; apply Subtype.ext
    exact stereoPoint_stereoCoord (sph1_coord (u : ↥(Sph 1))) hne
  continuous_toFun :=
    Continuous.subtype_mk (Continuous.subtype_mk stereoPoint_continuous stereoPoint_mem)
      stereoPoint_mem_sphMinusPole
  continuous_invFun := by
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro z h0
      have hne : (z : ↥(Sph 1)) ∈ sphMinusPole := z.2
      exact hne (sph1_zero_of_ne_pole (sph1_coord (z : ↥(Sph 1)))
        (by linarith [(sub_eq_zero.mp h0)]))

noncomputable def sphMinusPoleHomeoVal (t : ℝ) : ↥(Sph 1) :=
  ((sphMinusPoleHomeo t : ↥sphMinusPole) : ↥(Sph 1))

theorem sphMinusPoleHomeoVal_eq (t : ℝ) :
    sphMinusPoleHomeoVal t = ⟨stereoPoint t, stereoPoint_mem t⟩ := rfl

theorem sphMinusPoleHomeo_isEmbedding : Topology.IsEmbedding sphMinusPoleHomeoVal :=
  Topology.IsEmbedding.subtypeVal.comp sphMinusPoleHomeo.isEmbedding

theorem sphMinusPoleHomeo_range : Set.range sphMinusPoleHomeoVal = ({polePoint})ᶜ := by
  ext u
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, rfl⟩
    rw [sphMinusPoleHomeoVal_eq]
    intro h
    exact stereoPoint_ne_pole t (by
      have := congrArg (fun z : ↥(Sph 1) => (z : ES 2) 0) h
      simpa [polePoint, single_zero_apply] using this)
  · intro hu
    have hune : u ∈ sphMinusPole := by
      intro h; exact hu (Subtype.ext h)
    exact ⟨sphMinusPoleHomeo.symm ⟨u, hune⟩, by
      show sphMinusPoleHomeoVal (sphMinusPoleHomeo.symm ⟨u, hune⟩) = u
      show ((sphMinusPoleHomeo (sphMinusPoleHomeo.symm ⟨u, hune⟩) : ↥sphMinusPole) : ↥(Sph 1)) = u
      rw [sphMinusPoleHomeo.apply_symm_apply]⟩

noncomputable def stereo₁ : ↥(Sph 1) ≃ₜ OnePoint ℝ := by
  haveI hcs : CompactSpace ↥(Sph 1) := inferInstance
  haveI ht2 : T2Space ↥(Sph 1) := inferInstance
  refine (OnePoint.equivOfIsEmbeddingOfRangeEq polePoint sphMinusPoleHomeoVal ?_ ?_).symm
  · exact sphMinusPoleHomeo_isEmbedding
  · exact sphMinusPoleHomeo_range

theorem stereo₁_infty :
    stereo₁.symm ∞ = polePoint := by
  show (OnePoint.equivOfIsEmbeddingOfRangeEq polePoint sphMinusPoleHomeoVal
    sphMinusPoleHomeo_isEmbedding sphMinusPoleHomeo_range) ∞ = polePoint
  exact OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty polePoint sphMinusPoleHomeoVal
    sphMinusPoleHomeo_isEmbedding sphMinusPoleHomeo_range

/-! ### The punctured-anywhere chart of the round circle, transported to the square. -/

noncomputable def chart (v : ↥(Sph 1)) : ↥(Sph 1) ≃ₜ OnePoint ℝ :=
  (rotateSphereHomeo v).trans stereo₁

theorem chart_infty (v : ↥(Sph 1)) : (chart v).symm ∞ = v := by
  show (rotateSphereHomeo v).symm (stereo₁.symm ∞) = v
  rw [stereo₁_infty]
  apply (rotateSphereHomeo v).injective
  rw [(rotateSphereHomeo v).apply_symm_apply]
  apply Subtype.ext
  exact (rotateSphereHomeo_self v).symm

noncomputable def squareChart (w : RadialBoundaryExtension.Sphere) :
    RadialBoundaryExtension.Sphere ≃ₜ OnePoint ℝ :=
  NormSphereTransport.circleSquare.symm.trans (chart (NormSphereTransport.circleSquare.symm w))

theorem squareChart_infty (w : RadialBoundaryExtension.Sphere) :
    (squareChart w).symm ∞ = w := by
  show NormSphereTransport.circleSquare
    ((chart (NormSphereTransport.circleSquare.symm w)).symm ∞) = w
  rw [chart_infty]
  exact NormSphereTransport.circleSquare.apply_symm_apply w

/-! ### Any embedded arc misses a point of the square boundary. -/

theorem sphere_minus_point_preconnected (w : RadialBoundaryExtension.Sphere) :
    IsPreconnected {u : RadialBoundaryExtension.Sphere | u ≠ w} := by
  have hcont : Continuous (fun t : ℝ => (squareChart w).symm (t : OnePoint ℝ)) :=
    (squareChart w).symm.continuous.comp OnePoint.continuous_coe
  have hconn : IsPreconnected
      (Set.range (fun t : ℝ => (squareChart w).symm (t : OnePoint ℝ))) := by
    have himg := (isPreconnected_univ (α := ℝ)).image _ hcont.continuousOn
    rwa [Set.image_univ] at himg
  have hrange : Set.range (fun t : ℝ => (squareChart w).symm (t : OnePoint ℝ))
      = {u : RadialBoundaryExtension.Sphere | u ≠ w} := by
    ext u
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨t, rfl⟩ heq
      have h1 : (t : OnePoint ℝ) = squareChart w w := by
        have hh := congrArg (squareChart w) heq
        rwa [(squareChart w).apply_symm_apply] at hh
      have h2 : squareChart w w = ∞ := by
        have hh := congrArg (squareChart w) (squareChart_infty w)
        rw [(squareChart w).apply_symm_apply] at hh
        exact hh.symm
      exact OnePoint.coe_ne_infty t (h1.trans h2)
    · intro hune
      have hune' : squareChart w u ≠ ∞ := by
        intro h
        apply hune
        have hh := congrArg (squareChart w).symm h
        rwa [(squareChart w).symm_apply_apply, squareChart_infty] at hh
      obtain ⟨t, ht⟩ := OnePoint.ne_infty_iff_exists.mp hune'
      exact ⟨t, by rw [ht, (squareChart w).symm_apply_apply]⟩
  rwa [hrange] at hconn

theorem exists_omitted_point {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (ha : Continuous a) (hai : Function.Injective a) :
    ∃ w, w ∉ Set.range a := by
  by_contra hcon
  push_neg at hcon
  have hbij : Function.Bijective a := ⟨hai, hcon⟩
  have hhomeo : UnitInterval ≃ₜ RadialBoundaryExtension.Sphere :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a hbij) ha
  set mid : UnitInterval := ⟨(1 : ℝ) / 2, by constructor <;> norm_num⟩ with hmid
  have hdis : ¬ IsPreconnected {t : UnitInterval | t ≠ mid} := by
    rintro hpc
    have hL : IsOpen {t : UnitInterval | (t : ℝ) < 1 / 2} :=
      isOpen_lt continuous_subtype_val continuous_const
    have hR : IsOpen {t : UnitInterval | (1 : ℝ) / 2 < (t : ℝ)} :=
      isOpen_lt continuous_const continuous_subtype_val
    have hcov : {t : UnitInterval | t ≠ mid} ⊆
        {t : UnitInterval | (t : ℝ) < 1 / 2} ∪ {t : UnitInterval | (1 : ℝ) / 2 < (t : ℝ)} := by
      intro t ht
      rcases lt_trichotomy (t : ℝ) (1 / 2) with h | h | h
      · exact Or.inl h
      · exact absurd (Subtype.ext h : t = mid) ht
      · exact Or.inr h
    have hLne :
        ({t : UnitInterval | t ≠ mid} ∩ {t : UnitInterval | (t : ℝ) < 1 / 2}).Nonempty :=
      ⟨⟨0, by constructor <;> norm_num⟩,
        (fun h => by simpa [hmid] using congrArg Subtype.val h), by
          show (0 : ℝ) < 1 / 2; norm_num⟩
    have hRne : ({t : UnitInterval | t ≠ mid} ∩
        {t : UnitInterval | (1 : ℝ) / 2 < (t : ℝ)}).Nonempty :=
      ⟨⟨1, by constructor <;> norm_num⟩,
        (fun h => by simpa [hmid] using congrArg Subtype.val h), by
          show (1 : ℝ) / 2 < 1; norm_num⟩
    have hdisj : {t : UnitInterval | t ≠ mid} ∩
        ({t : UnitInterval | (t : ℝ) < 1 / 2} ∩ {t : UnitInterval | (1:ℝ) / 2 < (t : ℝ)}) = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, h1, h2⟩
      linarith
    exact absurd (hpc _ _ hL hR hcov hLne hRne) (by rw [hdisj]; exact Set.not_nonempty_empty)
  apply hdis
  have himg : {t : UnitInterval | t ≠ mid} = hhomeo ⁻¹' {u | u ≠ hhomeo mid} := by
    ext t; simp [hhomeo.injective.eq_iff]
  rw [himg]
  exact (sphere_minus_point_preconnected (hhomeo mid)).preimage_of_isOpenMap
    hhomeo.injective hhomeo.isOpenMap (fun x _ => hhomeo.surjective x)

/-! ### Extracting a real coordinate from an arc avoiding a puncture. -/

theorem arc_ne_infty {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (w : RadialBoundaryExtension.Sphere) (hw : w ∉ Set.range a) (t : UnitInterval) :
    squareChart w (a t) ≠ ∞ := by
  intro h
  apply hw
  refine ⟨t, ?_⟩
  have hh := congrArg (squareChart w).symm h
  rwa [(squareChart w).symm_apply_apply, squareChart_infty] at hh

noncomputable def arcCoordinate {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (w : RadialBoundaryExtension.Sphere) (hw : w ∉ Set.range a) : UnitInterval → ℝ :=
  fun t => (OnePoint.ne_infty_iff_exists.mp (arc_ne_infty (a := a) w hw t)).choose

theorem arcCoordinate_spec {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (w : RadialBoundaryExtension.Sphere) (hw : w ∉ Set.range a) (t : UnitInterval) :
    squareChart w (a t) = (arcCoordinate (a := a) w hw t : OnePoint ℝ) :=
  (OnePoint.ne_infty_iff_exists.mp (arc_ne_infty (a := a) w hw t)).choose_spec.symm

theorem arcCoordinate_continuous {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (ha : Continuous a) (w : RadialBoundaryExtension.Sphere) (hw : w ∉ Set.range a) :
    Continuous (arcCoordinate (a := a) w hw) := by
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have hfun : ((↑) : ℝ → OnePoint ℝ) ∘ (arcCoordinate (a := a) w hw) = (squareChart w) ∘ a := by
    funext t; exact (arcCoordinate_spec (a := a) w hw t).symm
  rw [hfun]
  exact (squareChart w).continuous.comp ha

theorem arcCoordinate_injective {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (hai : Function.Injective a) (w : RadialBoundaryExtension.Sphere) (hw : w ∉ Set.range a) :
    Function.Injective (arcCoordinate (a := a) w hw) := by
  intro s t hst
  apply hai
  apply (squareChart w).injective
  rw [arcCoordinate_spec (a := a) w hw s, arcCoordinate_spec (a := a) w hw t, hst]

end ExplicitCircleChart

/-! ### Assembling everything into `GluedDisksAreDisk`. -/

open ExplicitCircleChart AlignedDiskCharts IntervalArcExtension in
/-- Build the circle homeomorphism sending `edgePoint t` to whatever sphere point
tracks a given segment-derived arc `a`, for any arc that agrees on `sphereDisk`
with a chosen chart's `chartParam`. -/
theorem exists_matching_circle_homeomorph
    {p q : ℝ × ℝ} {S : Set (ℝ × ℝ)} (e : S ≃ₜ StandardDisk) (hS : segment ℝ p q ⊆ S)
    {a : UnitInterval → RadialBoundaryExtension.Sphere}
    (ha : Continuous a) (hai : Function.Injective a)
    (hcorr : ∀ t, RadialBoundaryExtension.sphereDisk (a t) =
      SegmentParametrization.chartParam e hS t) :
    ∃ b : RadialBoundaryExtension.Sphere ≃ₜ RadialBoundaryExtension.Sphere,
      ∀ t, RadialBoundaryExtension.sphereDisk (b (edgePoint t)) =
        SegmentParametrization.chartParam e hS t := by
  have hEdgeCont : Continuous edgePoint := by
    apply Continuous.subtype_mk
    fun_prop
  have hEdgeInj : Function.Injective edgePoint := by
    intro s t hst
    apply Subtype.ext
    have h1 := congrArg (fun z : RadialBoundaryExtension.Sphere => (z : ℝ × ℝ).2) hst
    simp only [edgePoint] at h1
    linarith
  obtain ⟨wEdge, hwEdge⟩ := exists_omitted_point hEdgeCont hEdgeInj
  obtain ⟨wA, hwA⟩ := exists_omitted_point ha hai
  refine ⟨matchArcs (squareChart wEdge) (squareChart wA)
    (arcCoordinate (a := edgePoint) wEdge hwEdge) (arcCoordinate (a := a) wA hwA)
    (arcCoordinate_continuous hEdgeCont wEdge hwEdge)
    (arcCoordinate_continuous ha wA hwA)
    (arcCoordinate_injective hEdgeInj wEdge hwEdge)
    (arcCoordinate_injective hai wA hwA), ?_⟩
  intro t
  have hkey := matched_disk_boundary (squareChart wEdge) (squareChart wA) edgePoint a
    (arcCoordinate (a := edgePoint) wEdge hwEdge) (arcCoordinate (a := a) wA hwA)
    (arcCoordinate_continuous hEdgeCont wEdge hwEdge)
    (arcCoordinate_continuous ha wA hwA)
    (arcCoordinate_injective hEdgeInj wEdge hwEdge)
    (arcCoordinate_injective hai wA hwA)
    (fun t => arcCoordinate_spec (a := edgePoint) wEdge hwEdge t)
    (fun t => arcCoordinate_spec (a := a) wA hwA t) t
  rw [RadialBoundaryExtension.diskHomeomorph_boundary] at hkey
  exact hkey.trans (hcorr t)

open ExplicitCircleChart AlignedDiskCharts IntervalArcExtension in
theorem gluedDisksAreDisk_holds : GluedDisksAreDisk := by
  intro S T hS hT hArc
  classical
  obtain ⟨eS⟩ := hS
  obtain ⟨eT⟩ := hT
  obtain ⟨p, q, hpq, hInter⟩ := hArc
  obtain ⟨hfrS, hfrT⟩ := segment_subset_frontier eS eT hpq hInter
  set r : BoundaryArcRequest :=
    { S := S, T := T, p := p, q := q, p_ne_q := hpq, leftDisk := ⟨eS⟩, rightDisk := ⟨eT⟩,
      sharedSegment := hInter } with hr
  have hSsub : segment ℝ p q ⊆ S := SegmentParametrization.segment_subset_left r
  have hTsub : segment ℝ p q ⊆ T := SegmentParametrization.segment_subset_right r
  have hSonSphere : ∀ t : UnitInterval,
      (SegmentParametrization.chartParam eS hSsub t : ℝ × ℝ) ∈
        RadialBoundaryExtension.Sphere := fun t =>
    disk_chart_maps_frontier_to_sphere eS
      (hSsub (SegmentParametrization.point_mem p q t))
      (hfrS (SegmentParametrization.point_mem p q t))
  have hTonSphere : ∀ t : UnitInterval,
      (SegmentParametrization.chartParam eT hTsub t : ℝ × ℝ) ∈
        RadialBoundaryExtension.Sphere := fun t =>
    disk_chart_maps_frontier_to_sphere eT
      (hTsub (SegmentParametrization.point_mem p q t))
      (hfrT (SegmentParametrization.point_mem p q t))
  set aS : UnitInterval → RadialBoundaryExtension.Sphere :=
    fun t => ⟨(SegmentParametrization.chartParam eS hSsub t : ℝ × ℝ), hSonSphere t⟩ with haS
  set aT : UnitInterval → RadialBoundaryExtension.Sphere :=
    fun t => ⟨(SegmentParametrization.chartParam eT hTsub t : ℝ × ℝ), hTonSphere t⟩ with haT
  have haScont : Continuous aS := by
    show Continuous (fun t => (⟨(SegmentParametrization.chartParam eS hSsub t : ℝ × ℝ),
      hSonSphere t⟩ : RadialBoundaryExtension.Sphere))
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp (SegmentParametrization.chartParam_continuous eS hSsub))
      hSonSphere
  have haTcont : Continuous aT := by
    show Continuous (fun t => (⟨(SegmentParametrization.chartParam eT hTsub t : ℝ × ℝ),
      hTonSphere t⟩ : RadialBoundaryExtension.Sphere))
    exact Continuous.subtype_mk
      (continuous_subtype_val.comp (SegmentParametrization.chartParam_continuous eT hTsub))
      hTonSphere
  have haSinj : Function.Injective aS := by
    intro s t hst
    apply SegmentParametrization.chartParam_injective eS hSsub hpq
    apply Subtype.ext
    exact congrArg (Subtype.val : RadialBoundaryExtension.Sphere → ℝ × ℝ) hst
  have haTinj : Function.Injective aT := by
    intro s t hst
    apply SegmentParametrization.chartParam_injective eT hTsub hpq
    apply Subtype.ext
    exact congrArg (Subtype.val : RadialBoundaryExtension.Sphere → ℝ × ℝ) hst
  have hScorr : ∀ t, RadialBoundaryExtension.sphereDisk (aS t) =
      SegmentParametrization.chartParam eS hSsub t := fun t => rfl
  have hTcorr : ∀ t, RadialBoundaryExtension.sphereDisk (aT t) =
      SegmentParametrization.chartParam eT hTsub t := fun t => rfl
  obtain ⟨bS, hbS⟩ := exists_matching_circle_homeomorph eS hSsub haScont haSinj hScorr
  obtain ⟨bT, hbT⟩ := exists_matching_circle_homeomorph eT hTsub haTcont haTinj hTcorr
  exact ⟨(attachingCharts r eS eT bS bT hbS hbT).homeomorph⟩




end Foundations.PlanarDiskConstruction.SchoenfliesDiskGluing
