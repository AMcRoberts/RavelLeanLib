/- Ravel Project, various models
Forward maps of individual factors and the return argument on constructed
quotients with their point additions. No group scheme structure is assumed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.QuotientPoints
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix TraceComparison IntermediateField
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option backward.defeqAttrib.useBackward true
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

abbrev factorObject : ClosedVariety := Over.mk (projection A)

def axisMap (j i : Index) : factorObject A ⟶ patch A ⊤ :=
  intoTop A (if i = j then 𝟙 _ else projection A ≫ liftPoint A 0) (by
    split
    · exact Category.id_comp _
    · rw [Category.assoc,lift_snd,Category.comp_id]; rfl)

def factorInto (j : Index) : factorObject A ⟶ totalObject A :=
  fourLift (Y := fun _ => patch A ⊤) (axisMap A j)

theorem axis_eval (j : Index) (x : Points A) :
    liftPoint A x ≫ (factorInto A j).left = (orderedPoint A (Pi.single j x)).left := by
  let a : closedOrigin ⟶ factorObject A := Over.homMk (liftPoint A x) (lift_snd A x)
  suffices h : a ≫ factorInto A j = orderedPoint A (Pi.single j x) from
    congrArg (fun z => z.left) h
  apply four_ext
  intro i
  change (a ≫ fourLift (Y := fun _ => patch A ⊤) (axisMap A j)) ≫
      fourProj (fun _ => patch A ⊤) i =
    orderedPoint A _ ≫ fourProj (fun _ => patch A ⊤) i
  rw [Category.assoc,four_lift_proj,orderedPoint,four_lift_proj]
  apply Over.OverMorphism.ext
  change liftPoint A x ≫ (if i = j then 𝟙 _ else projection A ≫ liftPoint A 0) ≫
    (baseExt A).topIso.inv = liftPoint A ((Pi.single j x : Quad A) i) ≫ (baseExt A).topIso.inv
  by_cases h : i = j
  · subst i; rw [if_pos rfl,Category.id_comp,Pi.single_eq_same]
  · rw [if_neg h,Pi.single_eq_of_ne h,← Category.assoc (liftPoint A x),← Category.assoc,
      lift_snd,Category.id_comp]

def forwardAxis (j : Index) : factorObject A ⟶ closedOrbit A d H n :=
  factorInto A j ≫ forwardOver A d H n

theorem geometric_forward (j : Index) (x : Points A) :
    liftPoint A x ≫ (forwardAxis A d H n j).left =
      (geometricOrbit A d H n (projectOrbit A d.basis H n (Pi.single j x))).toMul.left := by
  change _ = (quotientPoint A d H n _).toMul.left
  rw [quotient_point_eval,forwardAxis,Over.comp_left,← Category.assoc,axis_eval]
  rfl

def orbitSum (x y : closedPointsOf (closedOrbit A d H n)) :=
  let e := geometricOrbit A d H n
  e (e.symm x + e.symm y)

def respectsOrbitSum {k m : ℕ} (f : closedOrbit A d H k ⟶ closedOrbit A d H m) : Prop :=
  ∀ x y, (orbitSum A d H k x y).toMul ≫ f =
    (orbitSum A d H m (Additive.ofMul (x.toMul ≫ f)) (Additive.ofMul (y.toMul ≫ f))).toMul

theorem realized_return {k m : ℕ} (f : closedOrbit A d H k ≅ closedOrbit A d H m)
    (add : respectsOrbitSum A d H f.hom) : geometricReturn A d.basis H k m := by
  let a := geometricOrbit A d H k
  let c := geometricOrbit A d H m
  let e : closedPointsOf (closedOrbit A d H k) ≃ closedPointsOf (closedOrbit A d H m) :=
    { toFun := fun x => Additive.ofMul (x.toMul ≫ f.hom)
      invFun := fun x => Additive.ofMul (x.toMul ≫ f.inv)
      left_inv := fun x => congrArg Additive.ofMul (by simp; rfl)
      right_inv := fun x => congrArg Additive.ofMul (by simp; rfl) }
  let h : orbitQuotient A d.basis H k ≃+ orbitQuotient A d.basis H m := {
    toEquiv := a.trans (e.trans c.symm)
    map_add' := by
      intro x y
      have t : e (a (a.symm (a x) + a.symm (a y))) =
          c (c.symm (e (a x)) + c.symm (e (a y))) :=
        congrArg Additive.ofMul (add (a x) (a y))
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at t
      exact c.symm_apply_eq.mpr t }
  refine ⟨h,fun i j => ?_⟩
  refine ⟨(forwardAxis A d H k j).left ≫ f.hom.left ≫ globalBack A d H m i,?_,?_⟩
  · let r := (forwardAxis A d H k j).left
    let t := f.hom.left
    let v := globalBack A d H m i
    exact (Category.assoc r (t ≫ v) (projection A)).trans
      ((congrArg (fun w => r ≫ w) ((Category.assoc t v (projection A)).trans
        (congrArg (fun z => t ≫ z) (back_over A d H m i)))).trans
        ((Category.assoc r t (orbitBase A d H m)).symm.trans (forwardAxis A d H k j ≫ f.hom).w))
  · intro x
    rw [← Category.assoc,geometric_forward]
    let z := a (projectOrbit A d.basis H k (Pi.single j x))
    exact (Category.assoc z.toMul.left f.hom.left (globalBack A d H m i)).symm.trans
      (geometric_reverse A d H m i (e z))

theorem realized_sequence (sc : scalarEndomorphisms A)
    (bad : ¬ allComparisons A d.basis) :
    ∃ L : IntermediateField ℚ Closure, NumberField L ∧
      ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j, i < j →
        ∀ f : closedOrbit A d L.fixingSubgroup (s j) ≅ closedOrbit A d L.fixingSubgroup (s i),
          ¬ respectsOrbitSum A d L.fixingSubgroup f.hom := by
  obtain ⟨K,op,s,mono,sep⟩ := failure_depths A d.basis (scalar_on_points A sc) bad
  have fin := (field_degree op).1
  have nf : NumberField (fixedField K) := NumberField.of_module_finite ℚ _
  have : IsGalois ℚ Closure := absoluteGalois
  have h : (fixedField K).fixingSubgroup = K :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨K,Subgroup.isClosed_of_isOpen _ op⟩
  refine ⟨fixedField K,nf,s,mono,?_⟩
  rw [h]
  intro i j lt f ha
  exact sep i j lt (realized_return A d K f ha)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
