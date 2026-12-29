import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceReduction

/-! Simultaneous descent of the affine charts of a proper rational group
to smooth algebras over a single localization of the integers. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct Classical
noncomputable section

def awayRing (d : ℕ) : Subalgebra ℤ ℚ := Algebra.adjoin ℤ {(d : ℚ)⁻¹}

theorem clear (s : Finset ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ a ∈ s, a ∈ awayRing d := by
  let d := ∏ a ∈ s, a.den
  have pos : 0 < d := Finset.prod_pos (fun a _ => a.den_pos)
  refine ⟨d,pos,?_⟩
  intro a h
  have dvd : a.den ∣ d := Finset.dvd_prod_of_mem Rat.den h
  obtain ⟨k,hk⟩ := dvd
  have factor : a = (a.num : ℚ) * k * (d : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (Nat.cast_ne_zero.mpr pos.ne')).mpr
    rw [hk,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
  rw [factor]
  exact (awayRing d).mul_mem ((awayRing d).mul_mem ((awayRing d).intCast_mem _)
    ((awayRing d).natCast_mem _)) (Algebra.subset_adjoin (Set.mem_singleton _))

theorem common_base {I : Type*} [Fintype I] (S : I → Subalgebra ℤ ℚ)
    (fg : ∀ i, (S i).FG) : ∃ d : ℕ, 0 < d ∧ ∀ i, S i ≤ awayRing d := by
  choose t ht using fg
  obtain ⟨d,pos,mem⟩ := clear (Finset.univ.biUnion t)
  refine ⟨d,pos,?_⟩
  intro i
  rw [← ht i]
  exact Algebra.adjoin_le (fun a ha => mem a
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))

def DefinedOver (R : Subalgebra ℤ ℚ) (B : Type) [CommRing B] [Algebra ℚ B] : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : Algebra R T), Algebra.Smooth R T ∧
    Nonempty (B ≃ₐ[ℚ] ℚ ⊗[R] T)

theorem DefinedOver.enlarge {R S : Subalgebra ℤ ℚ} {B : Type} [CommRing B] [Algebra ℚ B]
    (desc : DefinedOver R B) (le : R ≤ S) : DefinedOver S B := by
  obtain ⟨T,ringT,algT,smooth,⟨e⟩⟩ := desc
  let : Algebra R S := (Subalgebra.inclusion le).toRingHom.toAlgebra
  have : IsScalarTower R S ℚ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨S ⊗[R] T,inferInstance,inferInstance,inferInstance,
    ⟨e.trans (Algebra.TensorProduct.cancelBaseChange R S ℚ ℚ T).symm⟩⟩

theorem descend_algebras {I : Type*} [Fintype I] (B : I → Type)
    [∀ i, CommRing (B i)] [∀ i, Algebra ℚ (B i)] [∀ i, Algebra.Smooth ℚ (B i)] :
    ∃ d : ℕ, 0 < d ∧ ∀ i, DefinedOver (awayRing d) (B i) := by
  have each (i : I) : ∃ S : Subalgebra ℤ ℚ, S.FG ∧ DefinedOver S (B i) := by
    obtain ⟨S,T,ringT,algT,fg,smooth,e⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ ℚ (B i)
    exact ⟨S,fg,T,ringT,algT,smooth,e⟩
  choose S fg desc using each
  obtain ⟨d,pos,le⟩ := common_base S fg
  exact ⟨d,pos,fun i => (desc i).enlarge (le i)⟩

theorem chart_algebra {X : Scheme} [IsAffine X] (π : X ⟶ base ℚ) [Smooth π] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B), Algebra.Smooth ℚ B ∧
      ∃ e : base B ≅ X, e.hom ≫ π = Spec.map (CommRingCat.ofHom (algebraMap ℚ B)) := by
  let e := X.isoSpec.symm
  let f := e.hom ≫ π
  obtain ⟨u,hu : Spec.map u = f⟩ := Spec.homEquiv.symm.surjective f
  have hs : Smooth (Spec.map u) := by rw [hu]; exact smooth_comp _ _
  have smooth : RingHom.Smooth u.hom := HasRingHomProperty.Spec_iff.mp hs
  let : Algebra ℚ _ := u.hom.toAlgebra
  exact ⟨_,inferInstance,u.hom.toAlgebra,RingHom.smooth_algebraMap.mp smooth,e,hu.symm⟩

theorem smooth_atlas (A : Over (base ℚ)) [GrpObj A] [IsProper A.hom]
    [GeometricallyIntegral A.hom] :
    ∃ (U : Scheme.OpenCover.{0} A.left) (_ : Fintype U.I₀) (d : ℕ), 0 < d ∧
      ∀ i, ∃ (B : Type) (_ : CommRing B) (_ : Algebra ℚ B),
        DefinedOver (awayRing d) B ∧
        ∃ e : base B ≅ U.X i, e.hom ≫ U.f i ≫ A.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ B)) := by
  let : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  have sa : Smooth A.hom := smooth_of_grpObj A.hom
  have compact : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let U : A.left.OpenCover := A.left.affineCover.finiteSubcover
  have smooth (i : U.I₀) : Smooth (U.f i ≫ A.hom) :=
    @smooth_comp _ _ (U.f i) _ A.hom inferInstance sa
  choose B ringB algB hs iso using fun i => chart_algebra (U.f i ≫ A.hom)
  obtain ⟨d,pos,eq⟩ := descend_algebras B
  exact ⟨U,inferInstance,d,pos,fun i => ⟨B i,ringB i,algB i,eq i,iso i⟩⟩

#print axioms common_base
#print axioms DefinedOver.enlarge
#print axioms descend_algebras
#print axioms smooth_atlas
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
