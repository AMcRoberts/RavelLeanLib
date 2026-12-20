/- Ravel Project, various models
One canonical affine chart around the identity across the whole tower `D_n = A⁴/K_n`.

1. **Origin box.** `originOpenA` is an affine open of `A` containing the identity point
   `originPoint`. The diagonal box `originBox = (U_A, U_A, U_A, U_A)` is a `QBox A`. Every unit
   section of `A` passes through `originPoint` (`one_base`), `[m]` fixes it (`power_origin`),
   and the zero of `A⁴` has `originPoint` in every coordinate (`nil_coord`).
2. **The identity lies in the origin chart at every depth.** The image of `0 ∈ A⁴` in the
   orbit quotient lies in the origin chart (`nil_mem_originChart`). Through the model
   isomorphism, the identity of `D_n` lies in the image of
   `fieldIn A d L n originBox : arithChart ⟶ D_n` for every `n` (`identity_mem_originChart`).
3. **Sections and lattices on the origin chart.** `originOpen n ⊆ D_n` is the image of the
   origin chart. It is affine and contains the identity (`originOpen_affine`,
   `identity_mem_originOpen`). Its sections are the arithmetic chart ring
   (`originSections`). They embed injectively in the level-`n` chart ring of `A⁴`
   (`originToLevel`, `originToLevel_injective`), landing in the `K_n`-fixed ring
   `towerFixedRing … n n ⊤` (`originToLevel_mem`). For an integral subring `R` of the
   arithmetic chart ring, `originLattice R` is the tangent lattice of `D_n` cut out by `R` on
   this chart (`mem_originLattice`).
4. **Traces factor through steps.** For `K ≤ K'`, the `K'`-trace is the relative trace over
   `K' ⧸ K` of the `K`-trace (`stableTrace_eq_relTrace`). -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CanonicalChartTrace
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Betti IntermediateField
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section TraceFactor
variable {T B : Type*} [Group T] [CommRing B] [MulSemiringAction T B]

/-- **Traces factor through relative traces.** For `K ≤ K'`, the `K'`-trace is the relative
trace over `K' ⧸ K` of the `K`-trace. -/
theorem stableTrace_eq_relTrace (K K' : Subgroup T) (hle : K ≤ K') [Fintype K] [Fintype K']
    (x : B) :
    stableTrace K' x =
      relTrace hle (stableTrace K x) (fun k hk => stableTrace_smul K ⟨k, hk⟩ x) := by
  classical
  let := Fintype.ofFinite (K' ⧸ K.subgroupOf K')
  rw [relTrace_eq, stableTrace,
    ← Finset.sum_fiberwise Finset.univ (fun k : K' => (QuotientGroup.mk k : K' ⧸ K.subgroupOf K'))]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H a =>
    rw [cosetMove_mk, stableTrace, Finset.smul_sum]
    refine Finset.sum_bij' (fun k hk => (⟨(a : T)⁻¹ * k, ?_⟩ : K))
      (fun k _ => a * ⟨k, hle k.2⟩) (fun _ _ => Finset.mem_univ _) (fun k _ => ?_)
      (fun k _ => ?_) (fun k _ => ?_) (fun k hk => ?_)
    · have hk' : (QuotientGroup.mk k : K' ⧸ K.subgroupOf K') = QuotientGroup.mk a :=
        (Finset.mem_filter.mp hk).2
      have := QuotientGroup.eq.mp hk'.symm
      exact this
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply QuotientGroup.eq.mpr
      show (((a : T) * (k : T))⁻¹ * (a : T)) ∈ K
      rw [mul_inv_rev, inv_mul_cancel_right]; exact K.inv_mem k.2
    · apply Subtype.ext
      change (a : T) * ((a : T)⁻¹ * (k : T)) = k
      rw [mul_inv_cancel_left]
    · apply Subtype.ext
      change (a : T)⁻¹ * ((a : T) * (k : T)) = k
      rw [inv_mul_cancel_left]
    · change (k : T) • x = (a : T) • (((a : T)⁻¹ * (k : T)) • x)
      rw [← mul_smul, mul_inv_cancel_left]
end TraceFactor


section Origin
variable (A : Variety) [GrpObj A]

instance unitVariety_subsingleton : Subsingleton (𝟙_ Variety).left :=
  show Subsingleton (Spec (CommRingCat.of ℚ)) from inferInstance

instance unitVariety_nonempty : Nonempty (𝟙_ Variety).left :=
  show Nonempty (Spec (CommRingCat.of ℚ)) from inferInstance

/-- The identity point of `A`. -/
def originPoint : A.left := (η[A] : 𝟙_ Variety ⟶ A).left (Classical.arbitrary _)

/-- Every unit section of `A` passes through the identity point. -/
theorem one_base {X : Variety} (x : X.left) : (1 : X ⟶ A).left x = originPoint A := by
  change (toUnit X ≫ η[A]).left x = _
  rw [Over.comp_left, Scheme.Hom.comp_apply]
  exact congrArg _ (Subsingleton.elim _ _)

theorem power_origin (m : ℕ) : rationalPower A m (originPoint A) = originPoint A := by
  have e : η[A] ≫ (𝟙 A) ^ m = (1 : 𝟙_ Variety ⟶ A) := by
    rw [MonObj.comp_pow, Category.comp_id]
    have : η[A] = (1 : 𝟙_ Variety ⟶ A) := by
      change η[A] = toUnit _ ≫ η[A]
      rw [toUnit_unique (toUnit (𝟙_ Variety)) (𝟙 _), Category.id_comp]
    rw [this, one_pow]
  have h := congrArg (fun f : 𝟙_ Variety ⟶ A => f.left (Classical.arbitrary _)) e
  simp only [Over.comp_left, Scheme.Hom.comp_apply] at h
  exact h.trans (one_base A _)
/-- A canonical affine open of `A` around the identity. -/
def originOpenA : A.left.Opens :=
  (exists_isAffineOpen_mem_and_subset (show originPoint A ∈ (⊤ : A.left.Opens) from trivial)).choose

theorem originOpenA_affine : IsAffineOpen (originOpenA A) :=
  (exists_isAffineOpen_mem_and_subset
    (show originPoint A ∈ (⊤ : A.left.Opens) from trivial)).choose_spec.1

theorem originPoint_mem : originPoint A ∈ originOpenA A :=
  (exists_isAffineOpen_mem_and_subset
    (show originPoint A ∈ (⊤ : A.left.Opens) from trivial)).choose_spec.2.1

/-- **The origin box** `(U_A, U_A, U_A, U_A)`. -/
def originBox : QBox A := ⟨fun _ => originOpenA A, fun _ => originOpenA_affine A⟩

end Origin

section OriginChart
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (H : Subgroup Galois)

/-- The zero section of `A⁴` has the identity point in every rational coordinate. -/
theorem nil_coord (T : ClosedVariety) (i : Index) (w : T.left) :
    rationalCoord A i ((nilFour A T).left w) = originPoint A := by
  have h : (sourceCoords A T (nilFour A T) i).toMul = 1 := by
    show (sourceCoords A T ((sourceCoords A T).symm 0) i).toMul = 1
    rw [Equiv.apply_symm_apply]; rfl
  have e := congrArg (fun f : rationalTest T ⟶ A => f.left w) h
  simp only at e
  rw [one_base] at e
  exact e


/-- **The identity of every orbit quotient lies in the origin chart.** For every depth `n`, the
image of the zero of `A⁴` in `A⁴/K_n` lies in the chart over the origin box. -/
theorem nil_mem_originChart (n : ℕ) (w : (𝟙_ ClosedVariety).left) :
    globalForward A d H n ((nilFour A (𝟙_ ClosedVariety)).left w) ∈
      Set.range (boxMap A d H n (extendBox A (originBox A))) := by
  have mem : ∀ i, rationalPower A (p ^ n) (rationalCoord A i ((nilFour A (𝟙_ ClosedVariety)).left w)) ∈
      (originBox A).val i := fun i => by
    rw [nil_coord, power_origin]; exact originPoint_mem A
  obtain ⟨z, hz⟩ := (rational_member A (originBox A) (p ^ n) _).mpr mem
  refine ⟨localForward A d H n (extendBox A (originBox A)) z, ?_⟩
  rw [← hz]
  exact (congrArg (fun h => h z) (forward_restrict A d H n (extendBox A (originBox A)))).symm
end OriginChart

section FieldChart
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)

theorem lift_one (T : FieldVariety L) : baseLift A d L n T 1 = 1 := by
  let e := (yonedaGrpObjIsoOfRepresentableBy _ _ (arithmeticRep A d L n)).hom.app (Opposite.op T)
  exact congrArg Subtype.val e.hom.map_one

theorem oldChart_model (U : QBox A) :
    oldChart A d L n U ≫ (modelIso A d L n).hom = changedChart A d L n U := by
  have h1 : colimit.ι (geoDiagram A d L n) U ≫ colimit.desc _ (oldCone A d L n) =
      oldChart A d L n U := colimit.ι_desc _ _
  rw [← h1]
  change (colimit.ι (geoDiagram A d L n) U ≫ colimit.desc _ (oldCone A d L n)) ≫
    (inv (colimit.desc _ (oldCone A d L n)) ≫ colimit.desc _ (changedCone A d L n)) = _
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact colimit.ι_desc _ _

instance forgetTest_surjective (T : FieldVariety L) : Surjective (forgetTest T) :=
  MorphismProperty.pullback_fst (P := @Surjective) _ _ inferInstance

/-- **The origin chart contains the identity at every depth.** -/
theorem identity_mem_originChart :
    identityPoint L (arithObject A d L n) ∈ Set.range (fieldIn A d L n (originBox A)) := by
  obtain ⟨y, hy⟩ : ∃ y : (liftedTest (pointTest L)).left, forgetTest (pointTest L) y = pointBase L :=
    (forgetTest (pointTest L)).surjective (pointBase L)
  have h1 : identityPoint L (arithObject A d L n) =
      fieldProjection A d L n ((baseLift A d L n (pointTest L) 1).left y) := by
    have e := congrArg (fun f => f y) (lift_projection A d L n (pointTest L) 1)
    simp only [Scheme.Hom.comp_apply] at e
    refine Eq.trans ?_ e.symm
    exact (congrArg (fun x => (1 : pointTest L ⟶ arithObject A d L n).left x) hy).symm
  rw [lift_one] at h1
  have h2 : (1 : liftedTest (pointTest L) ⟶ closedOrbit A d L.fixingSubgroup n).left y =
      globalForward A d L.fixingSubgroup n ((nilFour A (𝟙_ ClosedVariety)).left
        ((toUnit (liftedTest (pointTest L))).left y)) := by
    change (toUnit _ ≫ targetZero A d L.fixingSubgroup n).left y = _
    rw [targetZero, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    rfl
  obtain ⟨z, hz⟩ := nil_mem_originChart A d L.fixingSubgroup n
    ((toUnit (liftedTest (pointTest L))).left y)
  refine ⟨arithProjection A d L n (originBox A) z, ?_⟩
  rw [h1, h2, ← hz]
  have sq := congrArg (fun f => f z) (changed_square A d L n (originBox A)).w
  simp only [Scheme.Hom.comp_apply] at sq
  rw [sq, ← oldChart_model]
  rfl
end FieldChart

section OriginSections
attribute [local instance] levelAction
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (L : IntermediateField ℚ Closure) (n : ℕ)

/-- **The canonical origin open of `D_n`**: the image of the origin chart. -/
def originOpen : (arithObject A d L n).left.Opens := fieldIn A d L n (originBox A) ''ᵁ ⊤

theorem originOpen_affine : IsAffineOpen (originOpen A d L n) :=
  (isAffineOpen_top (arithChart A d L n (originBox A))).image_of_isOpenImmersion
    (fieldIn A d L n (originBox A))

theorem identity_mem_originOpen : identityPoint L (arithObject A d L n) ∈ originOpen A d L n := by
  obtain ⟨z, hz⟩ := identity_mem_originChart A d L n
  exact ⟨z, trivial, hz⟩

/-- Sections of `D_n` on the origin open are the arithmetic chart ring. -/
def originSections :
    Γ((arithObject A d L n).left, originOpen A d L n) ≅
      CommRingCat.of (arithRing A d L n (originBox A)) :=
  (fieldIn A d L n (originBox A)).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- **Sections of `D_n` on the origin open, read on the level-`n` chart of `A⁴`.** -/
def originToLevel :
    Γ((arithObject A d L n).left, originOpen A d L n) →+* levelRing A (originBox A) (p := p) n :=
  ((geoRing A d L n (originBox A)).subtype.comp (arithRing A d L n (originBox A)).subtype).comp
    (originSections A d L n).hom.hom

theorem originToLevel_injective : Function.Injective (originToLevel A d L n) := by
  intro x y h
  have h' : (originSections A d L n).hom.hom x = (originSections A d L n).hom.hom y :=
    Subtype.ext (Subtype.ext h)
  have := congrArg (originSections A d L n).inv.hom h'
  simpa using this

/-- **Sections of `D_n` on the canonical origin open are `K_n`-fixed functions on the
level-`n` chart of `A⁴`.** -/
theorem originToLevel_mem (s : Γ((arithObject A d L n).left, originOpen A d L n)) :
    originToLevel A d L n s ∈
      towerFixedRing A (originBox A) d.basis L.fixingSubgroup n n ⊤ := by
  rw [towerFixedRing_top]
  exact ((originSections A d L n).hom.hom s).val.property

/-- **The canonical tangent lattice of `D_n`** on the origin open, cut out by an integral
subring `R` of the arithmetic chart ring. -/
def originLattice (R : Subring (arithRing A d L n (originBox A))) :
    AddSubgroup (Additive (tangent (closedPoint L) (arithObject A d L n))) :=
  chartLattice L (originOpen_affine A d L n) (identity_mem_originOpen A d L n)
    ((originSections A d L n).inv.hom '' (R : Set (arithRing A d L n (originBox A))))

theorem mem_originLattice (R : Subring (arithRing A d L n (originBox A)))
    (x : Additive (tangent (closedPoint L) (arithObject A d L n))) :
    x ∈ originLattice A d L n R ↔ ∀ r ∈ R,
      tangentDerivFun L (originOpen_affine A d L n) (identity_mem_originOpen A d L n) x.toMul
        ((originSections A d L n).inv.hom r) ∈ integralClosure ℤ L := by
  constructor
  · intro h r hr; exact h _ ⟨r, hr, rfl⟩
  · rintro h _ ⟨r, hr, rfl⟩; exact h r hr
end OriginSections

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
