/- Ravel Project, various models
A geometric point in an affine chart of finite type is fixed by
the open subgroup fixing the images of the chart generators. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfacePoints

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem eventually_fixed (x : Closure) : ∀ᶠ g : Galois in 𝓝 1, g x = x := by
  have : Algebra.IsAlgebraic ℚ Closure := AlgebraicClosure.isAlgebraic ℚ
  have op := stabilizer_isOpen_of_isIntegral (K := ℚ) x
  exact op.mem_nhds (Subgroup.one_mem _)

theorem affine_fixed {S : Type} [CommRing S] (φ : ℚ →+* S) (finite : φ.FiniteType)
    (f : S →+* Closure) :
    ∀ᶠ g : Galois in 𝓝 1, ∀ x, g (f x) = f x := by
  let := φ.toAlgebra
  let a : S →ₐ[ℚ] Closure := { f with
    commutes' := fun r => DFunLike.congr_fun
      (Subsingleton.elim (f.comp φ) (algebraMap ℚ Closure)) r }
  have fg : Algebra.FiniteType ℚ S := finite
  obtain ⟨s,hs⟩ := fg.out
  have h : ∀ᶠ g : Galois in 𝓝 1, ∀ x ∈ s, g (f x) = f x :=
    (eventually_all_finset s).mpr fun x _ => eventually_fixed (f x)
  filter_upwards [h] with g hg
  have eq : g.toAlgHom.comp a = a := AlgHom.ext_of_adjoin_eq_top hs hg
  exact fun x => DFunLike.congr_fun eq x

theorem spec_fixed {S : CommRingCat} (h : Spec S ⟶ Base) [LocallyOfFiniteType h]
    (f : Spec (.of Closure) ⟶ Spec S) :
    ∀ᶠ g : Galois in 𝓝 1, (onSpec g).left ≫ f = f := by
  obtain ⟨r,rfl : Spec.map r = h⟩ := Spec.homEquiv.symm.surjective h
  obtain ⟨a,rfl : Spec.map a = f⟩ := Spec.homEquiv.symm.surjective f
  have ft : RingHom.FiniteType r.hom := HasRingHomProperty.Spec_iff.mp ‹_›
  filter_upwards [affine_fixed r.hom ft a.hom] with g hg
  change Spec.map (CommRingCat.ofHom g.toRingEquiv.toRingHom) ≫ Spec.map a = Spec.map a
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext hg)

theorem scheme_fixed {X : Scheme} (h : X ⟶ Base) [LocallyOfFiniteType h]
    (f : Spec (.of Closure) ⟶ X) :
    ∀ᶠ g : Galois in 𝓝 1, (onSpec g).left ≫ f = f := by
  let x := f (IsLocalRing.closedPoint Closure)
  let j := X.affineCover.idx x
  let u := X.affineCover.f j
  have inc : Set.range f ⊆ Set.range u := by
    rintro _ ⟨z,rfl⟩
    rw [Subsingleton.elim z (IsLocalRing.closedPoint Closure)]
    exact X.affineCover.covers x
  let a := IsOpenImmersion.lift u f inc
  let i := (X.affineCover.X j).isoSpec
  have e : (a ≫ i.hom) ≫ i.inv ≫ u = f := by
    rw [Category.assoc,i.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac u f inc
  filter_upwards [spec_fixed (i.inv ≫ u ≫ h) (a ≫ i.hom)] with g hg
  calc
    _ = (onSpec g).left ≫ (a ≫ i.hom) ≫ i.inv ≫ u := by rw [e]
    _ = _ := by rw [← Category.assoc,hg,e]

variable (A : Variety) [CategoryTheory.GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

open scoped CategoryTheory.MonObj in
theorem point_fixed (x : Points A) : ∀ᶠ g : Galois in 𝓝 1, action A g x = x := by
  filter_upwards [scheme_fixed A.hom x.toMul.left] with g hg
  exact congrArg Additive.ofMul (Over.OverMorphism.ext hg)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
