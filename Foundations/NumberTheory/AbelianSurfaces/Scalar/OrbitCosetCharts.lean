/- Ravel Project, various models
The open separators supplied by the actual moving geometric quotients. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedTraceCosets
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitKernelClosure
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerVolume

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CategoryTheory.CartesianMonoidalCategory Matrix Betti TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Q" => projectOrbit A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Y" => principalOrbit A d

omit [GrpObj A] [GeometricallyIntegral A.hom] in
private theorem originEvaluate_injective : Function.Injective (originEvaluate A) := by
  intro x y eq
  funext i
  apply eval_inj A
  have ex (v : Quad A) : totalCoord A i (originEvaluate A v) = evaluate A (v i) :=
    congrArg (fun f : ClosedBase ⟶ baseExt A => f (IsLocalRing.closedPoint Closure))
      (ordered_eval A v i)
  rw [← ex, ← ex, eq]

private def movingOrbitPoint (n : ℕ) (x : Quad A) : ((Y) n).left :=
  globalForward A d H n (originEvaluate A x)

private theorem movingOrbitPoint_closed (n : ℕ) (x : Quad A) :
    IsClosed {movingOrbitPoint A d n x} := by
  have : IsProper ((Y) n).hom := orbit_proper A d H n
  let a := (pointProjection A d H n x).toMul
  have e : a.left (IsLocalRing.closedPoint Closure) = movingOrbitPoint A d n x :=
    congrArg (fun f : closedOrigin ⟶ (Y) n => f.left (IsLocalRing.closedPoint Closure))
      (point_projection_map A d H n x)
  rw [← e]
  exact ((pointEquivClosedPoint ((Y) n).hom) ⟨a.left,a.w⟩).property

/-- The actual downstairs open excluding one torsion image, pulled back
to the fixed original fourfold. -/
def movingCosetOpen (n : ℕ) (v : Quad A) : (totalSpace A).Opens :=
  (globalForward A d H n) ⁻¹ᵁ
    ⟨{movingOrbitPoint A d n v}ᶜ,(movingOrbitPoint_closed A d n v).isOpen_compl⟩

/-- The complement is exactly one coset of the growing orbit kernel,
as a subset of all scheme points. -/
theorem movingCosetOpen_compl (n : ℕ) (v : Quad A) :
    ((movingCosetOpen A d n v : Set (totalSpace A))ᶜ) =
      originEvaluate A '' {x : Quad A | ∃ g ∈ (K) n, x = v+g} := by
  classical
  ext x
  change (¬ globalForward A d H n x ≠ movingOrbitPoint A d n v) ↔ _
  rw [not_not]
  constructor
  · intro e
    have eq : globalForward A d H n (originEvaluate A v) =
        globalForward A d H n x := e.symm
    obtain ⟨g,hg⟩ := (global_fibre A H n d _ _).mp eq
    have moved : totalMove A d.basis H n g (originEvaluate A v) =
        originEvaluate A (v+g.val) :=
      congrArg (fun t : ClosedBase ⟶ totalSpace A => t (IsLocalRing.closedPoint Closure))
        (ordered_translate A d.basis H n v g)
    exact ⟨v+g.val,⟨g.val,g.property,rfl⟩,moved.symm.trans hg⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    have moved : totalMove A d.basis H n ⟨g,hg⟩ (originEvaluate A v) =
        originEvaluate A (v+g) :=
      congrArg (fun t : ClosedBase ⟶ totalSpace A => t (IsLocalRing.closedPoint Closure))
        (ordered_translate A d.basis H n v ⟨g,hg⟩)
    exact ((global_fibre A H n d _ _).mpr ⟨⟨g,hg⟩,moved⟩).symm

/-- At the first precision the moving open contains the whole zero coset
and omits the other primitive coset, at every tower depth. -/
theorem movingCosetOpen_separates_first (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (n : ℕ) (u v : (K) n) :
    let t := matrixPoints A d.basis 1 X
    originEvaluate A u.val ∈ movingCosetOpen A d n t ∧
      originEvaluate A (t+v.val) ∉ movingCosetOpen A d n t := by
  let t := matrixPoints A d.basis 1 X
  have hcompl := movingCosetOpen_compl A d n t
  refine ⟨?_,?_⟩
  · by_contra h
    have mem : originEvaluate A u.val ∈ ((movingCosetOpen A d n t : Set (totalSpace A))ᶜ) := h
    rw [hcompl] at mem
    obtain ⟨x,⟨g,hg,rfl⟩,eq⟩ := mem
    have e := originEvaluate_injective A eq
    have ht : (Q) n t = 0 := by
      have e' := congrArg ((Q) n) e
      rw [map_add, (project_zero A d.basis H _ _).mpr hg, add_zero,
        (project_zero A d.basis H _ _).mpr u.property] at e'
      exact e'
    have horder := primitive_trace_point_order A d W X hit ann n 1
    change addOrderOf ((Q) n t) = p^1 at horder
    rw [ht, addOrderOf_zero, pow_one] at horder
    exact (Fact.out : p.Prime).ne_one horder.symm
  · change originEvaluate A (t+v.val) ∈ ((movingCosetOpen A d n t : Set (totalSpace A))ᶜ)
    rw [hcompl]
    exact ⟨_,⟨v.val,v.property,rfl⟩,rfl⟩

/-- A repeated separator in this particular geometric construction
would force the two orbit kernels to be equal. -/
theorem movingCosetOpen_eq_kernel (m n : ℕ) (v : Quad A)
    (eq : movingCosetOpen A d m v = movingCosetOpen A d n v) : (K) m = (K) n := by
  have e := congrArg (fun U : (totalSpace A).Opens => ((U : Set (totalSpace A))ᶜ)) eq
  rw [movingCosetOpen_compl, movingCosetOpen_compl] at e
  have eqcosets := Set.image_injective.mpr (originEvaluate_injective A) e
  ext x
  constructor
  · intro h
    have mem : v+x ∈ {y : Quad A | ∃ g ∈ (K) m, y=v+g} := ⟨x,h,rfl⟩
    rw [eqcosets] at mem
    obtain ⟨g,hg,eg⟩ := mem
    exact (add_left_cancel eg).symm ▸ hg
  · intro h
    have mem : v+x ∈ {y : Quad A | ∃ g ∈ (K) n, y=v+g} := ⟨x,h,rfl⟩
    rw [← eqcosets] at mem
    obtain ⟨g,hg,eg⟩ := mem
    exact (add_left_cancel eg).symm ▸ hg

/-- On the stable part of the tower the moving open never repeats.
The strict change is the actual growth of the orbit kernels. -/
theorem movingCosetOpen_eventually_distinct :
    ∃ M, ∀ n ≥ M, ∀ j > 0, ∀ v, movingCosetOpen A d (n+1) v ≠
      movingCosetOpen A d (n+1+j) v := by
  obtain ⟨M,r,_,bound,volume⟩ := tower_volume A d
  refine ⟨M,fun n hn j hj v e => ?_⟩
  have ek := movingCosetOpen_eq_kernel A d (n+1) (n+1+j) v e
  have hcard := volume n hn j
  rw [← ek] at hcard
  have : Finite ((K) (n+1)) := kernel_finite A d.basis H _
  have pos : 0 < Nat.card ((K) (n+1)) := Nat.card_pos
  have one : 1 = p^((16-r)*j) := Nat.eq_of_mul_eq_mul_left pos
    ((Nat.mul_one _).trans hcard)
  have positive : (16-r)*j ≠ 0 := Nat.mul_ne_zero (by omega) hj.ne'
  exact (Nat.one_lt_pow positive (Fact.out : p.Prime).one_lt).ne one

/-- Fix a torsion label before varying the tower depth. Its matched
branch is the restriction of a fixed affine morphism of the original fourfold. -/
def originAffineBranch (j : ℕ) (v : Quad A) : totalObject A ⟶ totalObject A :=
  ((𝟙 (totalObject A)) ^ (p^j)) ≫ originTranslate A (v-p^j • v)

theorem originAffineBranch_ordered (j : ℕ) (u v : Quad A) :
    orderedPoint A (u+v) ≫ originAffineBranch (p := p) A j v =
      orderedPoint A (p^j • u + v) := by
  have pw : (orderedPoint A (u+v))^(p^j) = orderedPoint A (p^j • (u+v)) :=
    congrArg Additive.toMul (map_nsmul (framePoints A).toAddMonoidHom (p^j) (u+v)).symm
  unfold originAffineBranch originTranslate
  rw [← Category.assoc, MonObj.comp_pow, Category.comp_id, pw,
    MonObj.comp_mul, Category.comp_id, ← Category.assoc _ (toUnit (totalObject A)), comp_toUnit]
  have term : toUnit closedOrigin = 𝟙 closedOrigin := toUnit_unique _ _
  rw [term, Category.id_comp]
  have h := congrArg Additive.toMul ((framePoints A).map_add (p^j • (u+v)) (v-p^j • v))
  change orderedPoint A ((p^j • (u+v)) + (v-p^j • v)) =
    orderedPoint A (p^j • (u+v)) * orderedPoint A (v-p^j • v) at h
  rw [← h, nsmul_add]
  congr 1
  abel

/-- Pushing the fixed branch down the target leg gives precisely the
matched point of the cut on its labelled source coset. -/
theorem originAffineBranch_matches_cut {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (m j k : ℕ) (le : M+k ≤ m) (u v : Quad A)
    (hu : u ∈ (K) (m+j+k)) (hv : p^k • v = 0)
    (x : fullCut A d (m+j) k) (e : (Q) (m+j) (u+v) = x.val) :
    (orderedPoint A (u+v) ≫ originAffineBranch (p := p) A j v) ≫ forwardOver A d H m =
      (geometricGroupEquiv A d H m (matchCut A d hm m j k le x).val).toMul := by
  rw [originAffineBranch_ordered, match_formula A d hm m j k le x ⟨_,hu⟩ hv e]
  exact (point_projection_map A d H m (p^j • u+v)).symm

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
