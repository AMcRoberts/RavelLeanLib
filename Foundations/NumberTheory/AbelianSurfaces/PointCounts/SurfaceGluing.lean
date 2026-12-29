import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceOverlap

/-! A finite system of affine charts, closed under nonempty finite
intersections. All restriction maps act on the common integral rings. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct Classical
noncomputable section

variable {X : Scheme} {U V W : X.Opens}
    {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
    [Algebra ℚ B] [Algebra ℚ C] [Algebra ℚ D]

def restrictRing (a : base B ≅ U.toScheme) (b : base C ≅ V.toScheme)
    (le : V ≤ U) : B →ₐ[ℚ] C :=
  (Spec.preimage (b.hom ≫ X.homOfLE le ≫ a.inv)).hom.toRatAlgHom

theorem restrictRing_spec (a : base B ≅ U.toScheme) (b : base C ≅ V.toScheme) (le : V ≤ U) :
    Spec.map (CommRingCat.ofHom (restrictRing a b le).toRingHom) =
      b.hom ≫ X.homOfLE le ≫ a.inv :=
  Spec.map_preimage _

theorem restrictRing_comp (a : base B ≅ U.toScheme) (b : base C ≅ V.toScheme)
    (c : base D ≅ W.toScheme) (i : V ≤ U) (j : W ≤ V) :
    (restrictRing b c j).comp (restrictRing a b i) = restrictRing a c (j.trans i) := by
  have eq : CommRingCat.ofHom (restrictRing a b i).toRingHom ≫
      CommRingCat.ofHom (restrictRing b c j).toRingHom =
      CommRingCat.ofHom (restrictRing a c (j.trans i)).toRingHom := by
    apply Spec.map_injective
    rw [Spec.map_comp,restrictRing_spec,restrictRing_spec,restrictRing_spec]
    simp only [Category.assoc,Iso.inv_hom_id_assoc,Scheme.homOfLE_homOfLE_assoc]
  exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) x

structure Atlas (A : Over (base ℚ)) where
  I : Type
  indices : Fintype I
  U : I → A.left.Opens
  cover : ∀ x : A.left, ∃ i, x ∈ U i
  meet : ∀ i j, ∃ k, U k = U i ⊓ U j
  B : I → Type
  [ringB : ∀ i, CommRing (B i)]
  [algB : ∀ i, Algebra ℚ (B i)]
  chart : ∀ i, base (B i) ≅ (U i).toScheme
  compat : ∀ i, (chart i).hom ≫ (U i).ι ≫ A.hom =
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (B i)))
  d : ℕ
  positive : 0 < d
  s : ∀ i, Finset (B i)
  descends : ∀ i, Spreads (awayRing d) (s i)
  maps : ∀ i j, ∀ h : U j ≤ U i,
    Set.MapsTo (restrictRing (chart i) (chart j) h)
      (Algebra.adjoin (awayRing d) (s i : Set (B i)))
      (Algebra.adjoin (awayRing d) (s j : Set (B j)))

attribute [instance] Atlas.indices Atlas.ringB Atlas.algB

theorem integral_atlas (A : Over (base ℚ)) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom] :
    Nonempty (Atlas A) := by
  let : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  have sa : Smooth A.hom := smooth_of_grpObj A.hom
  have sep : A.left.IsSeparated := by
    constructor
    rw [← terminal.comp_from A.hom]
    infer_instance
  have compact : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let v : Scheme.OpenCover.{0} A.left := A.left.affineCover.finiteSubcover
  let I := {s : Finset v.I₀ // s.Nonempty}
  let U : I → A.left.Opens := fun i => ⨅ j ∈ (i.val : Set v.I₀), (v.f j).opensRange
  have aff (i : I) : IsAffine (U i).toScheme :=
    IsAffineOpen.biInf (i.val : Set v.I₀) i.val.finite_toSet i.property
      (fun j _ => isAffineOpen_opensRange (v.f j))
  have sm (i : I) : Smooth ((U i).ι ≫ A.hom) :=
    @smooth_comp _ _ (U i).ι _ A.hom inferInstance sa
  choose B ringB algB smooth chart compat using fun i => chart_algebra ((U i).ι ≫ A.hom)
  let J := {e : I × I // U e.2 ≤ U e.1}
  let src (e : J) := e.val.1
  let dst (e : J) := e.val.2
  let f (e : J) := restrictRing (chart (src e)) (chart (dst e)) e.property
  obtain ⟨d,s,positive,spread,res⟩ := descend_diagram B src dst f
  refine ⟨⟨I,inferInstance,U,?_,?_,B,chart,compat,d,positive,s,spread,
    fun i j h => res ⟨(i,j),h⟩⟩⟩
  · intro x
    refine ⟨⟨{v.idx x},Finset.singleton_nonempty _⟩,?_⟩
    simp only [U,Finset.coe_singleton,iInf_singleton]
    exact v.covers x
  intro i j
  refine ⟨⟨i.val ∪ j.val,i.property.mono Finset.subset_union_left⟩,?_⟩
  simp only [U,Finset.coe_union,iInf_union]

namespace Atlas
variable {A : Over (base ℚ)} (a : Atlas A)

abbrev coord (i : a.I) := Algebra.adjoin (awayRing a.d) (a.s i : Set (a.B i))

def transition {i j : a.I} (h : a.U j ≤ a.U i) :
    a.coord i →ₐ[awayRing a.d] a.coord j :=
  (((restrictRing (a.chart i) (a.chart j) h).restrictScalars (awayRing a.d)).comp
    (a.coord i).val).codRestrict (a.coord j) (fun x => a.maps i j h x.property)

theorem transition_comp {i j k : a.I} (h : a.U j ≤ a.U i) (g : a.U k ≤ a.U j) :
    (a.transition g).comp (a.transition h) = a.transition (g.trans h) := by
  apply AlgHom.ext
  intro x
  exact Subtype.ext (DFunLike.congr_fun (restrictRing_comp (a.chart i) (a.chart j)
    (a.chart k) h g) x.val)

theorem transition_id (i : a.I) :
    a.transition (le_refl (a.U i)) = AlgHom.id (awayRing a.d) (a.coord i) := by
  have e : (restrictRing (a.chart i) (a.chart i) le_rfl).toRingHom = RingHom.id (a.B i) := by
    have eq : CommRingCat.ofHom (restrictRing (a.chart i) (a.chart i) le_rfl).toRingHom =
        𝟙 (CommRingCat.of (a.B i)) := by
      apply Spec.map_injective
      rw [restrictRing_spec,Scheme.homOfLE_rfl,Category.id_comp,Iso.hom_inv_id,Spec.map_id]
    exact congrArg CommRingCat.Hom.hom eq
  exact AlgHom.ext fun x => Subtype.ext (DFunLike.congr_fun e x.val)

end Atlas

#print axioms Atlas.transition_comp
#print axioms Atlas.transition_id
#print axioms restrictRing_comp
#print axioms integral_atlas
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
