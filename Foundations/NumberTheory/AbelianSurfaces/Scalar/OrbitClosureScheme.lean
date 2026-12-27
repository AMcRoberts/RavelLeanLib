/- Ravel Project, various models
The reduced induced scheme on the fixed fourfold's orbit closure. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitKernelClosure

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {X Y : Scheme}

/-- A reduced source maps into the reduced induced closed subscheme
whenever its set-theoretic range is contained there. -/
theorem factor_reduced_closed_range [IsReduced X] (f : X ⟶ Y) [QuasiCompact f]
    (Z : Closeds Y) (range : Set.range f ⊆ Z) :
    ∃ g : X ⟶ (Scheme.IdealSheafData.vanishingIdeal Z).subscheme,
      g ≫ (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = f := by
  have rad : f.ker.radical = f.ker := by
    ext U a
    rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp ha
      apply RingHom.mem_ker.mpr
      apply IsNilpotent.eq_zero
      exact ⟨n,(map_pow (f.app U.1).hom a n).symm.trans (RingHom.mem_ker.mp hn)⟩
    · intro ha
      exact (Ideal.le_radical :
        RingHom.ker (f.app U.1).hom ≤ (RingHom.ker (f.app U.1).hom).radical) ha
  have sub : f.ker.support ≤ Z := by
    change (f.ker.support : Set Y) ⊆ (Z : Set Y)
    rw [Scheme.Hom.support_ker]
    exact closure_minimal range Z.isClosed
  have le : Scheme.IdealSheafData.vanishingIdeal Z ≤ f.ker := by
    have h := Scheme.IdealSheafData.vanishingIdeal_antimono sub
    rw [Scheme.IdealSheafData.vanishingIdeal_support, rad] at h
    exact h
  exact ⟨f.toImage ≫ Scheme.IdealSheafData.inclusion le,
    by rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]⟩

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

abbrev orbitClosedSupport : Closeds (totalSpace A) :=
  ⟨orbitKernelClosure A d,isClosed_closure⟩

abbrev orbitClosureIdeal := Scheme.IdealSheafData.vanishingIdeal (orbitClosedSupport A d)

abbrev orbitClosureScheme : Scheme := (orbitClosureIdeal A d).subscheme

abbrev orbitClosureι : orbitClosureScheme A d ⟶ totalSpace A :=
  (orbitClosureIdeal A d).subschemeι

theorem orbitClosureScheme_range : Set.range (orbitClosureι A d) = orbitKernelClosure A d := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal (orbitClosedSupport A d)

theorem orbitClosureScheme_reduced : IsReduced (orbitClosureScheme A d) := by
  let I := orbitClosureIdeal A d
  have chart (i : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X i) := by
    change IsReduced (Spec (.of (Γ(totalSpace A,i.1) ⧸ I.ideal i)))
    have red : _root_.IsReduced (Γ(totalSpace A,i.1) ⧸ I.ideal i) :=
      (Ideal.isRadical_iff_quotient_reduced _).mp (by
        unfold I orbitClosureIdeal
        rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
        exact PrimeSpectrum.isRadical_vanishingIdeal _)
    infer_instance
  let := chart
  exact IsReduced.of_openCover (orbitClosureScheme A d) I.subschemeCover.openCover

/-- Fixed translations by closure points lift through the actual reduced
closed subscheme, by the closed-support calculation. -/
theorem orbitClosureScheme_translate (u : Quad A) (hu : u ∈ orbitClosureGeometricPoints A d) :
    ∃ g : orbitClosureScheme A d ⟶ orbitClosureScheme A d,
      g ≫ orbitClosureι A d = orbitClosureι A d ≫ (originTranslate A u).left := by
  let f := orbitClosureι A d ≫ (originTranslate A u).left
  have : IsReduced (orbitClosureScheme A d) := orbitClosureScheme_reduced A d
  have : IsIso (originTranslate A u).left :=
    (Over.forget _).map_isIso (originTranslationIso A u).hom
  have : QuasiCompact f := by dsimp [f]; infer_instance
  apply factor_reduced_closed_range f (orbitClosedSupport A d)
  rintro _ ⟨x,rfl⟩
  rw [Scheme.Hom.comp_apply]
  change (originTranslate A u).left (orbitClosureι A d x) ∈ orbitKernelClosure A d
  have shift : ∀ y ∈ orbitKernelClosure A d, (originTranslate A u).left y ∈ orbitKernelClosure A d := by
    apply closure_minimal _ (isClosed_closure.preimage (originTranslate A u).left.continuous)
    rintro _ ⟨v,⟨n,hv⟩,rfl⟩
    change (originTranslate A u).left (originEvaluate A v) ∈ orbitKernelClosure A d
    rw [originTranslate_evaluate]
    exact (orbitClosureGeometricPoints A d).add_mem
      (originEvaluate_mem_orbitKernelClosure A d hv) hu
  apply shift
  rw [← orbitClosureScheme_range]
  exact ⟨x,rfl⟩

abbrev orbitClosureBase : orbitClosureScheme A d ⟶ ClosedBase :=
  orbitClosureι A d ≫ totalBase A

theorem orbitClosureBase_proper : IsProper (orbitClosureBase A d) := by
  dsimp only [orbitClosureBase]
  infer_instance

private def orbitClosureTranslation (u : Quad A) (hu : u ∈ orbitClosureGeometricPoints A d) :
    orbitClosureScheme A d ⟶ orbitClosureScheme A d :=
  (orbitClosureScheme_translate A d u hu).choose

private theorem orbitClosureTranslation_fac (u : Quad A) (hu : u ∈ orbitClosureGeometricPoints A d) :
    orbitClosureTranslation A d u hu ≫ orbitClosureι A d =
      orbitClosureι A d ≫ (originTranslate A u).left :=
  (orbitClosureScheme_translate A d u hu).choose_spec

/-- The inverse translation preserves the same reduced induced scheme. -/
def orbitClosureTranslationIso (u : Quad A) (hu : u ∈ orbitClosureGeometricPoints A d) :
    orbitClosureScheme A d ≅ orbitClosureScheme A d := by
  let g := orbitClosureTranslation A d u hu
  let h := orbitClosureTranslation A d (-u) ((orbitClosureGeometricPoints A d).neg_mem hu)
  let e := originTranslationIso A u
  have fg : g ≫ orbitClosureι A d = orbitClosureι A d ≫ e.hom.left :=
    orbitClosureTranslation_fac A d u hu
  have fh : h ≫ orbitClosureι A d = orbitClosureι A d ≫ e.inv.left :=
    orbitClosureTranslation_fac A d (-u) ((orbitClosureGeometricPoints A d).neg_mem hu)
  have l : e.hom.left ≫ e.inv.left = 𝟙 _ :=
    congrArg (fun f : totalObject A ⟶ totalObject A => f.left) e.hom_inv_id
  have r : e.inv.left ≫ e.hom.left = 𝟙 _ :=
    congrArg (fun f : totalObject A ⟶ totalObject A => f.left) e.inv_hom_id
  refine ⟨g,h,?_,?_⟩ <;> apply (cancel_mono (orbitClosureι A d)).mp
  · rw [Category.assoc, fh, ← Category.assoc, fg, Category.assoc, l,
      Category.comp_id, Category.id_comp]
  · rw [Category.assoc, fg, ← Category.assoc, fh, Category.assoc, r,
      Category.comp_id, Category.id_comp]

private theorem orbitClosure_closed_tuple (z : orbitClosureScheme A d) (hz : IsClosed {z}) :
    ∃ u : Quad A, originEvaluate A u = orbitClosureι A d z ∧ u ∈ orbitClosureGeometricPoints A d := by
  have hz' : IsClosed {orbitClosureι A d z} := by
    simpa only [Set.image_singleton] using (orbitClosureι A d).isClosedMap {z} hz
  let a := pointOfClosedPoint (totalBase A) (orbitClosureι A d z) hz'
  let b : closedOrigin ⟶ totalObject A := Over.homMk a (pointOfClosedPoint_comp _ _ _)
  obtain ⟨u,e⟩ := ordered_surj A b
  have eq : originEvaluate A u = orbitClosureι A d z :=
    (congrArg (fun t : closedOrigin ⟶ totalObject A => t.left (IsLocalRing.closedPoint Closure)) e).trans
      (pointOfClosedPoint_apply _ _ _ _)
  refine ⟨u,eq,?_⟩
  change originEvaluate A u ∈ orbitKernelClosure A d
  rw [eq, ← orbitClosureScheme_range]
  exact ⟨z,rfl⟩

/-- Smoothness of the reduced closure follows from translations alone.
This does not require a pre-existing group scheme structure on it. -/
theorem orbitClosureBase_smooth : Smooth (orbitClosureBase A d) := by
  let f := orbitClosureBase A d
  have : IsProper f := orbitClosureBase_proper A d
  have : IsReduced (orbitClosureScheme A d) := orbitClosureScheme_reduced A d
  have : JacobsonSpace (orbitClosureScheme A d) := LocallyOfFiniteType.jacobsonSpace f
  have nonempty : Nonempty (orbitClosureScheme A d) := by
    have h := originEvaluate_mem_orbitKernelClosure A d ((orbitKernel A d.basis
      (principalFrame A d.basis) 0).zero_mem)
    rw [← orbitClosureScheme_range] at h
    exact ⟨h.choose⟩
  apply (Scheme.Hom.smoothLocus_eq_top_iff (f := f)).mp
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨z,hz,cz⟩ := nonempty_inter_closedPoints ⟨x,hx⟩
    f.smoothLocus.isOpen.isClosed_compl.isLocallyClosed
  obtain ⟨y,hy,cy⟩ := nonempty_inter_closedPoints
    f.dense_smoothLocus_of_perfectField.nonempty f.smoothLocus.isOpen.isLocallyClosed
  obtain ⟨u,e₁,hu⟩ := orbitClosure_closed_tuple A d y cy
  obtain ⟨v,e₂,hv⟩ := orbitClosure_closed_tuple A d z cz
  let w := v-u
  have hw := (orbitClosureGeometricPoints A d).sub_mem hv hu
  let e := orbitClosureTranslationIso A d w hw
  have fac : e.hom ≫ orbitClosureι A d = orbitClosureι A d ≫ (originTranslate A w).left :=
    orbitClosureTranslation_fac A d w hw
  have moved : e.hom y = z := by
    apply (orbitClosureι A d).isClosedEmbedding.injective
    change (e.hom ≫ orbitClosureι A d) y = _
    rw [fac, Scheme.Hom.comp_apply, ← e₁, originTranslate_evaluate,
      show u+w = v by dsimp [w]; abel, e₂]
  have base : e.hom ≫ f = f := by
    change e.hom ≫ orbitClosureι A d ≫ totalBase A = _
    rw [← Category.assoc, fac, Category.assoc]
    exact congrArg (orbitClosureι A d ≫ ·) (originTranslate A w).w
  have pre : e.hom ⁻¹ᵁ f.smoothLocus = f.smoothLocus := by
    rw! [Scheme.Hom.preimage_smoothLocus_eq, base]
    rfl
  have mem : y ∈ e.hom ⁻¹ᵁ f.smoothLocus := pre.symm ▸ hy
  exact hz (moved ▸ mem)

abbrev orbitClosureObject : ClosedVariety := Over.mk (orbitClosureBase A d)

def orbitClosureInclusion : orbitClosureObject A d ⟶ totalObject A :=
  Over.homMk (orbitClosureι A d) rfl

/-- Products of maps from a reduced test scheme into the closed support
factor through that same reduced closed subscheme. -/
theorem orbitClosure_mul_reduced_test {T : ClosedVariety} [IsReduced T.left]
    [LocallyOfFiniteType T.hom] [NoetherianSpace T.left] (f g : T ⟶ orbitClosureObject A d) :
    ∃ h : T ⟶ orbitClosureObject A d,
      h ≫ orbitClosureInclusion A d = (f ≫ orbitClosureInclusion A d) * (g ≫ orbitClosureInclusion A d) := by
  let i := orbitClosureInclusion A d
  let q := (f ≫ i) * (g ≫ i)
  have : JacobsonSpace T.left := LocallyOfFiniteType.jacobsonSpace T.hom
  have range : Set.range q.left ⊆ orbitClosedSupport A d := by
    have closed : IsClosed (q.left ⁻¹' orbitKernelClosure A d) :=
      isClosed_closure.preimage q.left.continuous
    have incl : closedPoints T.left ⊆ q.left ⁻¹' orbitKernelClosure A d := by
      intro z hz
      let a := pointOfClosedPoint T.hom z hz
      let b : closedOrigin ⟶ T := Over.homMk a (pointOfClosedPoint_comp _ _ _)
      obtain ⟨x,ex⟩ := ordered_surj A (b ≫ f ≫ i)
      obtain ⟨y,ey⟩ := ordered_surj A (b ≫ g ≫ i)
      have ea : a (IsLocalRing.closedPoint Closure) = z := pointOfClosedPoint_apply _ _ _ _
      have hx : x ∈ orbitClosureGeometricPoints A d := by
        change originEvaluate A x ∈ orbitKernelClosure A d
        rw [← orbitClosureScheme_range]
        refine ⟨(b ≫ f).left (IsLocalRing.closedPoint Closure),?_⟩
        exact congrArg (fun w : closedOrigin ⟶ totalObject A => w.left
          (IsLocalRing.closedPoint Closure)) (Category.assoc _ _ _ |>.trans ex.symm)
      have hy : y ∈ orbitClosureGeometricPoints A d := by
        change originEvaluate A y ∈ orbitKernelClosure A d
        rw [← orbitClosureScheme_range]
        refine ⟨(b ≫ g).left (IsLocalRing.closedPoint Closure),?_⟩
        exact congrArg (fun w : closedOrigin ⟶ totalObject A => w.left
          (IsLocalRing.closedPoint Closure)) (Category.assoc _ _ _ |>.trans ey.symm)
      have eq : b ≫ q = orderedPoint A (x+y) := by
        change b ≫ ((f ≫ i)*(g ≫ i)) = _
        rw [MonObj.comp_mul, ← ex, ← ey]
        exact (congrArg Additive.toMul ((framePoints A).map_add x y)).symm
      have ez := congrArg (fun w : closedOrigin ⟶ totalObject A => w.left
        (IsLocalRing.closedPoint Closure)) eq
      change q.left (a (IsLocalRing.closedPoint Closure)) = originEvaluate A (x+y) at ez
      change q.left z ∈ orbitKernelClosure A d
      rw [← ea, ez]
      exact (orbitClosureGeometricPoints A d).add_mem hx hy
    have all := closure_minimal incl closed
    rw [closure_closedPoints] at all
    rintro _ ⟨z,rfl⟩
    exact all (Set.mem_univ z)
  obtain ⟨h,eq⟩ := factor_reduced_closed_range q.left (orbitClosedSupport A d) range
  have base : h ≫ orbitClosureBase A d = T.hom := by
    change h ≫ orbitClosureι A d ≫ totalBase A = _
    rw [← Category.assoc,eq]
    exact q.w
  exact ⟨Over.homMk h base,Over.OverMorphism.ext eq⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
