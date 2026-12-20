/- Ravel Project, various models
The quotient is a scheme over the geometric field. The four structure
maps agree by affine descent. Every section lifts to the fourth power. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitFibres
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] projection_proper

theorem section_closed {X : Scheme} (f : X ⟶ ClosedBase) (s : ClosedBase ⟶ X)
    (hs : s ≫ f = 𝟙 _) : IsClosed {s (IsLocalRing.closedPoint Closure)} := by
  have := isClosedImmersion_of_comp_eq_id f s hs
  have e := s.isClosedEmbedding.isClosed_range
  rwa [Set.range_eq_singleton] at e
  exact fun x => congrArg s (Subsingleton.elim _ _)

theorem section_ext {X : Scheme} (f : X ⟶ ClosedBase) (s t : ClosedBase ⟶ X)
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _)
    (same : s (IsLocalRing.closedPoint Closure) = t (IsLocalRing.closedPoint Closure)) :
    s = t := by
  have := isClosedImmersion_of_comp_eq_id f t ht
  have : LocallyOfFiniteType (pullback.fst s t) := inferInstance
  have : JacobsonSpace ↥(pullback s t) := LocallyOfFiniteType.jacobsonSpace (pullback.fst s t)
  obtain ⟨z,_,_⟩ := Scheme.Pullback.exists_preimage_pullback _ _ same
  obtain ⟨w,_,hw⟩ := nonempty_inter_closedPoints (Z := Set.univ)
    ⟨z,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  let a := pointOfClosedPoint (pullback.fst s t) w hw
  have e : a ≫ pullback.fst s t = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  have h : pullback.fst s t = pullback.snd s t := by
    have c := congrArg (fun u => u ≫ f) (pullback.condition (f := s) (g := t))
    simpa only [Category.assoc,hs,ht,Category.comp_id] using c
  have c := congrArg (fun u => a ≫ u) (pullback.condition (f := s) (g := t))
  simpa only [← h,← Category.assoc,e,Category.id_comp] using c

theorem section_lift {X Y : Scheme} (f : X ⟶ ClosedBase) [LocallyOfFiniteType f]
    (g : Y ⟶ ClosedBase) (u : X ⟶ Y) (e : u ≫ g = f)
    (onto : Function.Surjective u) (s : ClosedBase ⟶ Y) (hs : s ≫ g = 𝟙 _) :
    ∃ a : ClosedBase ⟶ X, a ≫ f = 𝟙 _ ∧ a ≫ u = s := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨z,hz⟩ := onto (s (IsLocalRing.closedPoint Closure))
  obtain ⟨w,hw,cw⟩ := nonempty_inter_closedPoints
    (Z := u ⁻¹' {s (IsLocalRing.closedPoint Closure)}) ⟨z,hz⟩
    ((section_closed g s hs).preimage u.continuous).isLocallyClosed
  let a := pointOfClosedPoint f w cw
  have ea : a ≫ f = 𝟙 _ := pointOfClosedPoint_comp _ _ _
  refine ⟨a,ea,section_ext g _ s (by rw [Category.assoc,e,ea]) hs ?_⟩
  rw [Scheme.Hom.comp_apply,show a (IsLocalRing.closedPoint Closure) = w from
    pointOfClosedPoint_apply _ _ _ _]
  exact hw

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (H : Subgroup Galois) (n : ℕ)

abbrev totalObject := fourProduct (fun i => patch A ((⊤ : Index → (baseExt A).Opens) i))
abbrev totalBase : totalSpace A ⟶ ClosedBase := (totalObject A).hom
def orbitBase := globalBack A d H n (.inl 0) ≫ projection A
def closedOrbit : ClosedVariety := Over.mk (orbitBase A d H n)

theorem pair_proper (X Y : ClosedVariety) [IsProper X.hom] [IsProper Y.hom] :
    IsProper (X ⊗ Y).hom := by
  change IsProper (pullback.fst X.hom Y.hom ≫ X.hom)
  infer_instance

omit [GrpObj A] [GeometricallyIntegral A.hom] in
instance total_proper : IsProper (totalBase A) := by
  have h : IsProper (patch A ⊤).hom := by
    change IsProper ((baseExt A).topIso.hom ≫ projection A)
    infer_instance
  have q := pair_proper (patch A ⊤) (patch A ⊤)
  exact pair_proper _ _

omit [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem coord_over (i : Index) : totalCoord A i ≫ projection A = totalBase A := by
  rw [totalCoord,Category.assoc]
  exact (fourProj (fun j => patch A ((⊤ : Index → (baseExt A).Opens) j)) i).w

theorem composite_base (i : Index) :
    globalForward A d H n ≫ globalBack A d H n i ≫ projection A = totalBase A := by
  rw [← Category.assoc,global_multiplication,Category.assoc,affine_over,coord_over]

theorem affine_cancel {Y : Scheme} [IsAffine Y] (f g : orbitScheme A d H n ⟶ Y)
    (eq : globalForward A d H n ≫ f = globalForward A d H n ≫ g) : f = g := by
  apply colimit.hom_ext
  intro U
  have := upstairs_affine A d n U
  have test := descend_affine A d.basis H n (pre_stable (p := p) A n U.val)
    (localForward A d H n U ≫ boxMap A d H n U ≫ g) (fun a => by
      rw [← Category.assoc,localForward,projection_fixed])
  apply test.unique
  · change localForward A d H n U ≫ boxMap A d H n U ≫ f = _
    rw [← Category.assoc,← forward_restrict,Category.assoc,eq,← Category.assoc,
      forward_restrict,Category.assoc]
  · rfl

theorem back_over (i : Index) : globalBack A d H n i ≫ projection A = orbitBase A d H n :=
  affine_cancel A d H n _ _ ((composite_base A d H n i).trans
    (composite_base A d H n (.inl 0)).symm)

def forwardOver : totalObject A ⟶ closedOrbit A d H n :=
  Over.homMk (globalForward A d H n) (composite_base A d H n _)

theorem lift_orbit_point (x : closedPointsOf (closedOrbit A d H n)) :
    ∃ y : closedPointsOf (totalObject A), y.toMul ≫ forwardOver A d H n = x.toMul := by
  obtain ⟨a,h,e⟩ := section_lift (totalBase A) (orbitBase A d H n) (globalForward A d H n)
    (composite_base A d H n _) (global_onto A d H n) x.toMul.left x.toMul.w
  exact ⟨Additive.ofMul (Over.homMk a h),Over.OverMorphism.ext e⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
