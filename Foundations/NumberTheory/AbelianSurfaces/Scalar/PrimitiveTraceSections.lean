/- Ravel Project, various models
The surface torsion count and translated section tests for a finite trace character. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizationLocalFrames
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TowerVolume
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceReturn
import Mathlib.Topology.KrullDimension

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti Opposite TopologicalSpace
open scoped CategoryTheory.MonObj BigOperators
attribute [local instance] projection_proper

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)

private def surfaceTorsionStep (k : ℕ) :
    traceSurfaceTorsion (p := p) A (k+1) ≃
      traceSurfaceTorsion (p := p) A k × {x : Points A // p • x = 0} where
  toFun x :=
    let y : traceSurfaceTorsion (p := p) A k := ⟨p • x.val, by
      change p^k • (p • x.val) = 0
      rw [← mul_smul, ← pow_succ]
      exact x.property⟩
    (y,⟨x.val - d.divide y.val, by
      rw [smul_sub, d.right, sub_self]⟩)
  invFun z := ⟨d.divide z.1.val + z.2.val, by
    change p^(k+1) • (d.divide z.1.val + z.2.val) = 0
    rw [pow_succ, mul_smul, smul_add, d.right, z.2.property, add_zero]
    exact z.1.property⟩
  left_inv x := Subtype.ext (by
    change d.divide (p • x.val) + (x.val - d.divide (p • x.val)) = x.val
    abel)
  right_inv z := by
    have y : p • (d.divide z.1.val + z.2.val) = z.1.val := by
      rw [smul_add, d.right, z.2.property, add_zero]
    exact Prod.ext (Subtype.ext y) (Subtype.ext (by
      change d.divide z.1.val + z.2.val - d.divide (p • (d.divide z.1.val + z.2.val)) = z.2.val
      rw [y]
      abel))

include d in
/-- Count the points on the single surface axis at every depth. -/
theorem traceSurfaceTorsion_card (k : ℕ) : Nat.card (traceSurfaceTorsion (p := p) A k) = (p^k)^4 := by
  induction k with
  | zero =>
    have sub : Subsingleton (traceSurfaceTorsion (p := p) A 0) := ⟨fun a b => Subtype.ext (by
      have za : a.val = 0 := by simpa only [pow_zero, one_nsmul] using
        (show p^0 • a.val = 0 from a.property)
      have zb : b.val = 0 := by simpa only [pow_zero, one_nsmul] using
        (show p^0 • b.val = 0 from b.property)
      exact za.trans zb.symm)⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨sub, inferInstance⟩, pow_zero, one_pow]
  | succ k ih =>
    rw [Nat.card_congr (surfaceTorsionStep A d k), Nat.card_prod, ih, level_one_card d,
      show p^(k+1) = p^k*p from pow_succ p k, mul_pow]

/-- All geometric fibres of multiplication by (p^k) are torsion cosets.
This counts distinct geometric points, independently of intersection multiplicities. -/
theorem trace_multiplication_fibre_card (d : FirstLevel A p) (k : ℕ) (y : Points A) :
    Nat.card {z : baseExt A // affineMap A (p^k) 0 z = evaluate A y} = (p^k)^4 := by
  have div : ∃ a : Points A, p^k • a = y := by
    induction k with
    | zero => exact ⟨y, by simp⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      exact ⟨d.divide a, by rw [pow_succ, mul_smul, d.right, ha]⟩
  obtain ⟨a,ha⟩ := div
  let g (x : traceSurfaceTorsion (p := p) A k) :
      {z : baseExt A // affineMap A (p^k) 0 z = evaluate A y} :=
    ⟨evaluate A (a+x), by rw [affine_on_point, add_zero, smul_add, ha,
      show p^k • x.val = 0 from x.property, add_zero]⟩
  have inj : Function.Injective g := by
    intro x x' eq
    apply Subtype.ext
    exact add_left_cancel (eval_inj A (congrArg Subtype.val eq))
  have onto : Function.Surjective g := by
    rintro ⟨z,hz⟩
    have closed : IsClosed {z} := by
      let f := affineMap A (p^k) 0
      let S := f ⁻¹' ({evaluate A y} : Set (baseExt A))
      have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
      have cl : IsClosed S := (closed_eval A y).preimage f.continuous
      have finite : (S ∩ closedPoints (baseExt A)).Finite :=
        (closed_fibre A d k y).subset Set.inter_subset_left
      have cl' : IsClosed (S ∩ closedPoints (baseExt A)) := by
        rw [← Set.biUnion_of_singleton (S ∩ closedPoints (baseExt A))]
        exact finite.isClosed_biUnion (fun _ h => h.2)
      have eq : S ∩ closedPoints (baseExt A) = S :=
        cl'.closure_eq.symm.trans (closure_inter_closedPoints cl)
      exact (show z ∈ S ∩ closedPoints (baseExt A) from eq.symm ▸ (show z ∈ S from hz)).2
    obtain ⟨c,rfl⟩ := realize_closed A z closed
    rw [affine_on_point, add_zero] at hz
    have hc := eval_inj A hz
    refine ⟨⟨c-a, by change p^k • (c-a) = 0; rw [smul_sub, hc, ha, sub_self]⟩, ?_⟩
    apply Subtype.ext
    change evaluate A (a + (c-a)) = _
    rw [add_comm a, sub_add_cancel]
  exact (Nat.card_congr (Equiv.ofBijective g ⟨inj,onto⟩)).symm.trans (traceSurfaceTorsion_card A d k)

namespace LineBundleFrames

variable {X Y : Scheme} {I : Type} {U : I → Y.Opens} {V : I → X.Opens}

private abbrev restrictSection {V W : X.Opens} (h : W ≤ V) : Γ(X,V) →+* Γ(X,W) :=
  (X.presheaf.map (homOfLE h).op).hom

/-- A global framed section pulls back along the same map as its transition units. -/
def BundleSection.pullAlong {C : Cocycle U} (s : BundleSection C) (f : X ⟶ Y)
    (h : ∀ i, V i ≤ f ⁻¹ᵁ U i) : BundleSection (C.pullAcross f h) where
  value i := f.appLE (U i) (V i) (h i) (s.value i)
  overlap i j := by
    let e : V i ⊓ V j ≤ f ⁻¹ᵁ (U i ⊓ U j) := fun _ v => ⟨h i v.1,h j v.2⟩
    have hi : f.appLE _ _ (h i) ≫ X.presheaf.map (homOfLE inf_le_left).op =
        Y.presheaf.map (homOfLE inf_le_left).op ≫ f.appLE (U i ⊓ U j) (V i ⊓ V j) e := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    have hj : f.appLE _ _ (h j) ≫ X.presheaf.map (homOfLE inf_le_right).op =
        Y.presheaf.map (homOfLE inf_le_right).op ≫ f.appLE (U i ⊓ U j) (V i ⊓ V j) e := by
      rw [Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    change ((f.appLE _ _ _ ≫ X.presheaf.map (homOfLE inf_le_left).op) (s.value i)) *
        f.appLE _ _ e (C.transition i j).val =
      (f.appLE _ _ _ ≫ X.presheaf.map (homOfLE inf_le_right).op) (s.value j)
    rw [hi, hj]
    exact (map_mul (f.appLE _ _ e).hom _ _).symm.trans (congrArg (f.appLE _ _ e) (s.overlap i j))

/-- Multiplication of sections takes values in the tensor product of their bundles. -/
def BundleSection.mulTensor {C D : Cocycle U} (s : BundleSection C) (t : BundleSection D) :
    BundleSection (C.tensor D) where
  value i := s.value i * t.value i
  overlap i j := by
    change restrictSection inf_le_left (s.value i * t.value i) *
      ((C.transition i j).val * (D.transition i j).val) =
      restrictSection inf_le_right (s.value j * t.value j)
    simp only [map_mul]
    rw [mul_mul_mul_comm]
    exact congrArg₂ (· * ·) (s.overlap i j) (t.overlap i j)

/-- Cross multiplying the translated ratio gives a section of (t_u^*B ⊗ B).
The two terms use the same chart labels and transition units. -/
def BundleSection.translationCross {k : Type} [Field k] {B : Cocycle U}
    (s t : BundleSection B) (f : Y ⟶ Y) (π : Y ⟶ Spec (.of k)) (c : k)
    {J : Type} {W : J → Y.Opens} (l r : J → I)
    (hs : ∀ j, W j ≤ f ⁻¹ᵁ U (l j)) (ht : ∀ j, W j ≤ (𝟙 Y) ⁻¹ᵁ U (r j)) :
    BundleSection (((B.reindex l).pullAcross f hs).tensor ((B.reindex r).pullAcross (𝟙 Y) ht)) := by
  let reindex (a : BundleSection B) (j : J → I) : BundleSection (B.reindex j) :=
    ⟨fun i => a.value (j i), fun i i' => a.overlap (j i) (j i')⟩
  let translatedS := (reindex s l).pullAlong f hs
  let translatedT := (reindex t l).pullAlong f hs
  let originalS := (reindex s r).pullAlong (𝟙 Y) ht
  let originalT := (reindex t r).pullAlong (𝟙 Y) ht
  let terms : Bool → BundleSection _ := fun b =>
    if b then translatedT.mulTensor originalS else translatedS.mulTensor originalT
  exact BundleSection.linearCombination π terms (fun b => if b then -c else 1)

/-- Field-valued evaluation in the chosen line bundle frame. -/
def sectionAt {k : Type} [Field k] (a : Spec (.of k) ⟶ Y) {W : Y.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ W) : Γ(Y,W) →+* k :=
  ((a.appLE W ⊤ h) ≫ (Scheme.ΓSpecIso (.of k)).hom).hom

private theorem sectionAt_congr {k : Type} [Field k] {a b : Spec (.of k) ⟶ Y}
    (eq : a = b) {W : Y.Opens} (ha : ⊤ ≤ a ⁻¹ᵁ W) (hb : ⊤ ≤ b ⁻¹ᵁ W)
    (v : Γ(Y,W)) : sectionAt a ha v = sectionAt b hb v := by
  subst b
  rfl

private def sectionScalar {k : Type} [Field k] (π : Y ⟶ Spec (.of k)) (W : Y.Opens) :
    k →+* Γ(Y,W) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appLE ⊤ W (by rw [Scheme.Hom.preimage_top]; exact le_top)).hom

private theorem sectionAt_appLE {k : Type} [Field k] {a : Spec (.of k) ⟶ X}
    {W : X.Opens} (ha : ⊤ ≤ a ⁻¹ᵁ W) (f : X ⟶ Y) {O : Y.Opens}
    (h : W ≤ f ⁻¹ᵁ O) (v : Γ(Y,O)) :
    sectionAt a ha (f.appLE O W h v) =
      sectionAt (a ≫ f) (ha.trans (a.preimage_mono h)) v := by
  change ((f.appLE O W h ≫ a.appLE W ⊤ ha) ≫ (Scheme.ΓSpecIso (.of k)).hom) v =
    (((a ≫ f).appLE O ⊤ _ ≫ (Scheme.ΓSpecIso (.of k)).hom) v)
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem sectionAt_scalar {k : Type} [Field k] (π : Y ⟶ Spec (.of k))
    (a : Spec (.of k) ⟶ Y) (ha : a ≫ π = 𝟙 _) {W : Y.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ W) (v : k) : sectionAt a h (sectionScalar π W v) = v := by
  change sectionAt a h (π.appLE ⊤ W _ ((Scheme.ΓSpecIso (.of k)).inv v)) = v
  rw [sectionAt_appLE]
  unfold sectionAt
  have eq : (a ≫ π).appLE ⊤ ⊤ _ = (a ≫ π).appTop := Scheme.Hom.appLE_eq_app _
  rw [eq, ha, Scheme.Hom.id_appTop, Category.id_comp]
  exact congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of k => g v)
    (Scheme.ΓSpecIso (.of k)).inv_hom_id

theorem sectionAt_eq_zero_iff {k : Type} [Field k] (a : Spec (.of k) ⟶ Y) {W : Y.Opens}
    (h : ⊤ ≤ a ⁻¹ᵁ W) (v : Γ(Y,W)) :
    sectionAt a h v = 0 ↔ a (IsLocalRing.closedPoint k) ∉ Y.basicOpen v := by
  have e := Scheme.basicOpen_appLE a ⊤ W h v
  let w : Spec (.of k) := IsLocalRing.closedPoint k
  have mem : w ∈ (Spec (.of k)).basicOpen (a.appLE W ⊤ h v) ↔ a w ∈ Y.basicOpen v := by
    rw [e]
    exact ⟨fun h' => h'.2,fun h' => ⟨trivial,h'⟩⟩
  have nz (q : Γ(Spec (.of k),⊤)) :
      w ∈ (Spec (.of k)).basicOpen q ↔ (Scheme.ΓSpecIso (.of k)).hom q ≠ 0 := by
    constructor
    · intro hq zero
      have eq : q = 0 := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.injective
        (zero.trans (map_zero _).symm)
      simp [eq] at hq
    · intro hq
      have u : IsUnit q := (isUnit_map_iff (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv q).mp
        (isUnit_iff_ne_zero.mpr hq)
      rw [Scheme.basicOpen_of_isUnit _ u]
      exact trivial
  change (Scheme.ΓSpecIso (.of k)).hom (a.appLE W ⊤ h v) = 0 ↔ a w ∉ Y.basicOpen v
  simpa only [not_not] using (not_congr (mem.symm.trans (nz _))).symm

/-- Evaluating the cross section at a point gives the difference of the
two cross products, in the two independent local frames. -/
theorem BundleSection.translationCross_eval {k : Type} [Field k] {B : Cocycle U}
    (s t : BundleSection B) (f : Y ⟶ Y) (π : Y ⟶ Spec (.of k)) (c : k)
    {J : Type} {W : J → Y.Opens} (l r : J → I)
    (hs : ∀ j, W j ≤ f ⁻¹ᵁ U (l j)) (ht : ∀ j, W j ≤ (𝟙 Y) ⁻¹ᵁ U (r j))
    (a : Spec (.of k) ⟶ Y) (ha : a ≫ π = 𝟙 _) (j : J) (mem : ⊤ ≤ a ⁻¹ᵁ W j) :
    sectionAt a mem ((s.translationCross t f π c l r hs ht).value j) =
      sectionAt (a ≫ f) (mem.trans (a.preimage_mono (hs j))) (s.value (l j)) *
        sectionAt (a ≫ 𝟙 Y) (mem.trans (a.preimage_mono (ht j))) (t.value (r j)) -
      c * (sectionAt (a ≫ f) (mem.trans (a.preimage_mono (hs j))) (t.value (l j)) *
        sectionAt (a ≫ 𝟙 Y) (mem.trans (a.preimage_mono (ht j))) (s.value (r j))) := by
  let su := f.appLE _ _ (hs j) (s.value (l j))
  let tu := f.appLE _ _ (hs j) (t.value (l j))
  let sv := (𝟙 Y : Y ⟶ Y).appLE _ _ (ht j) (s.value (r j))
  let tv := (𝟙 Y : Y ⟶ Y).appLE _ _ (ht j) (t.value (r j))
  change sectionAt a mem (∑ b : Bool, sectionScalar π (W j) (if b then -c else 1) *
    (if b then tu * sv else su * tv)) = _
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, map_add, map_mul, sectionAt_scalar π a ha,
    one_mul, sub_eq_add_neg, neg_mul, su, tu, sv, tv, sectionAt_appLE]
  exact add_comm _ _

/-- The cross section vanishes at a point when the two nonzero-denominator
readings differ by the prescribed factor. -/
theorem BundleSection.translationCross_vanishes {k : Type} [Field k] {B : Cocycle U}
    (s t : BundleSection B) (f : Y ⟶ Y) (π : Y ⟶ Spec (.of k)) (c : k)
    {J : Type} {W : J → Y.Opens} (l r : J → I)
    (hs : ∀ j, W j ≤ f ⁻¹ᵁ U (l j)) (ht : ∀ j, W j ≤ (𝟙 Y) ⁻¹ᵁ U (r j))
    (a : Spec (.of k) ⟶ Y) (ha : a ≫ π = 𝟙 _)
    (agree : ∀ j (mem : ⊤ ≤ a ⁻¹ᵁ W j),
      let u := sectionAt (a ≫ f) (mem.trans (a.preimage_mono (hs j)))
      let v := sectionAt (a ≫ 𝟙 Y) (mem.trans (a.preimage_mono (ht j)))
      u (t.value (l j)) ≠ 0 ∧ v (t.value (r j)) ≠ 0 ∧
        u (s.value (l j)) / u (t.value (l j)) =
          c * (v (s.value (r j)) / v (t.value (r j)))) :
    a (IsLocalRing.closedPoint k) ∉ (s.translationCross t f π c l r hs ht).nonvanishing := by
  intro h
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp h
  have mem : ⊤ ≤ a ⁻¹ᵁ W j := by
    intro q _
    have eq : q = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [eq]
    exact Y.basicOpen_le _ hj
  have atZero := (sectionAt_eq_zero_iff a mem ((s.translationCross t f π c l r hs ht).value j)).mp
  refine atZero ?_ hj
  rw [BundleSection.translationCross_eval s t f π c l r hs ht a ha j mem, sub_eq_zero]
  obtain ⟨hu,hv,eq⟩ := agree j mem
  have cross := (div_eq_div_iff hu hv).mp (eq.trans (mul_div_assoc _ _ _).symm)
  exact cross.trans (by ac_rfl)

/-- A representation by two sections, in each frame containing the point. -/
def BundleSection.representsAt {k : Type} [Field k] {B : Cocycle U} (s t : BundleSection B)
    (a : Spec (.of k) ⟶ Y) (c : k) : Prop :=
  ∀ i (h : ⊤ ≤ a ⁻¹ᵁ U i), sectionAt a h (t.value i) ≠ 0 ∧
    sectionAt a h (s.value i) / sectionAt a h (t.value i) = c

/-- The axis character uses the same canonical compatible primitive roots
as the character on the fourth power. -/
def traceAxisRoot (W : Four ℤ_[p]) (i : Index) (k : ℕ) :
    traceSurfaceTorsion (p := p) A k →+ Additive (rootsOfUnity (p^k) Closure) :=
  ((finiteRootLog ((primitiveRootTower p).primitive k)).symm.toAddMonoidHom).comp
    (traceOnAxis A d W i k)

theorem traceAxisRoot_eq_loss (W : Four ℤ_[p]) (i : Index) (m k : ℕ)
    (annihilates : ∀ Z : Four ℤ_[p], Z ∈ (inside
      (deepAlgebra (integralDual d.basis (action A)) (principalFrame A d.basis))).toSubmodule →
        (W * Z).trace = 0)
    (x : traceSurfaceTorsion (p := p) A k) :
    traceAxisRoot A d W i k x = (finiteRootLog ((primitiveRootTower p).primitive k)).symm
      (traceOnLoss A d W annihilates m k (traceTorsionToLoss A d m k (traceAxisInclusion A i k x))) :=
  congrArg (finiteRootLog ((primitiveRootTower p).primitive k)).symm
    (traceOnTorsion_eq_loss A d W annihilates m k (traceAxisInclusion A i k x)).symm

/-- The original and translated frames form a cover by their intersections. -/
theorem translationCrossChart_cover {f : Y ⟶ Y} (cover : ⊤ ≤ iSup U) :
    ⊤ ≤ iSup fun ij : I × I => f ⁻¹ᵁ U ij.1 ⊓ U ij.2 := by
  intro z _
  obtain ⟨l,hl⟩ := Opens.mem_iSup.mp (cover (show f z ∈ (⊤ : Y.Opens) from trivial))
  obtain ⟨r,hr⟩ := Opens.mem_iSup.mp (cover (show z ∈ (⊤ : Y.Opens) from trivial))
  exact Opens.mem_iSup.mpr ⟨(l,r),hl,hr⟩

/-- The actual trace on a fixed surface axis gives the vanishing of the
translated cross section at every point of that surface's torsion fibre. -/
theorem traceAxis_cross_vanishes {U : I → (baseExt A).Opens} {B : Cocycle U}
    (s t : BundleSection B) (W : Four ℤ_[p]) (i : Index) (k : ℕ)
    (rep : ∀ x : traceSurfaceTorsion (p := p) A k,
      s.representsAt t (liftPoint A x.val) ((traceAxisRoot A d W i k x).toMul.val : Closure))
    (u x : traceSurfaceTorsion (p := p) A k) :
    evaluate A x.val ∉
      (s.translationCross t (translateG A u.val) (projection A)
        ((traceAxisRoot A d W i k u).toMul.val : Closure) (J := I × I)
        (W := fun ij => (translateG A u.val) ⁻¹ᵁ U ij.1 ⊓ U ij.2)
        Prod.fst Prod.snd (fun _ => inf_le_left) (fun _ => inf_le_right)).nonvanishing := by
  let f := translateG A u.val
  let a := liftPoint A x.val
  let χ := traceAxisRoot A d W i k
  have translated : a ≫ f = liftPoint A (x+u).val := by
    change liftPoint A x.val ≫ affineMap A 1 u.val = liftPoint A (x.val+u.val)
    rw [affine_eval, one_smul]
  apply s.translationCross_vanishes t f (projection A) (χ u).toMul.val
    Prod.fst Prod.snd (fun _ => inf_le_left) (fun _ => inf_le_right) a (lift_snd A _)
  intro j mem
  let hu : ⊤ ≤ (a ≫ f) ⁻¹ᵁ U j.1 := mem.trans (a.preimage_mono (inf_le_left :
    f ⁻¹ᵁ U j.1 ⊓ U j.2 ≤ f ⁻¹ᵁ U j.1))
  let hv : ⊤ ≤ (a ≫ 𝟙 (baseExt A)) ⁻¹ᵁ U j.2 := mem.trans (a.preimage_mono (inf_le_right :
    f ⁻¹ᵁ U j.1 ⊓ U j.2 ≤ (𝟙 (baseExt A)) ⁻¹ᵁ U j.2))
  have ru := rep (x+u) j.1 (translated ▸ hu)
  have baseMem : ⊤ ≤ a ⁻¹ᵁ U j.2 := Category.comp_id a ▸ hv
  have rv := rep x j.2 baseMem
  have move (v : Γ(baseExt A,U j.1)) :
      sectionAt (a ≫ f) hu v = sectionAt (liftPoint A (x+u).val) (translated ▸ hu) v :=
    sectionAt_congr translated hu _ v
  have stay (v : Γ(baseExt A,U j.2)) :
      sectionAt (a ≫ 𝟙 _) hv v = sectionAt a baseMem v :=
    sectionAt_congr (Category.comp_id a) hv _ v
  change sectionAt (a ≫ f) hu (t.value j.1) ≠ 0 ∧
    sectionAt (a ≫ 𝟙 _) hv (t.value j.2) ≠ 0 ∧ _
  refine ⟨(move _).trans_ne ru.1,(stay _).trans_ne rv.1,?_⟩
  change sectionAt (a ≫ f) hu (s.value j.1) / sectionAt (a ≫ f) hu (t.value j.1) =
    (χ u).toMul.val * (sectionAt (a ≫ 𝟙 _) hv (s.value j.2) /
      sectionAt (a ≫ 𝟙 _) hv (t.value j.2))
  have first := (congrArg₂ (· / ·) (move (s.value j.1)) (move (t.value j.1))).trans ru.2
  have second := (congrArg₂ (· / ·) (stay (s.value j.2)) (stay (t.value j.2))).trans rv.2
  refine first.trans (?_ : ((χ (x + u)).toMul.val : Closure) = _)
  rw [second, map_add]
  exact mul_comm _ _

private theorem basicOpen_sum_avoids {J : Type} {W : Y.Opens} {y : Y}
    (s : Finset J) (z : J → Γ(Y,W))
    (zero : ∀ j ∈ s, y ∉ Y.basicOpen (z j)) : y ∉ Y.basicOpen (∑ j ∈ s, z j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    intro h
    have union := Y.basicOpen_add_le (z j) (∑ i ∈ s, z i) h
    change y ∈ Y.basicOpen (z j) ∨ y ∈ Y.basicOpen (∑ j ∈ s, z j) at union
    exact union.elim (zero j (Finset.mem_insert_self j s))
      (ih (fun i hi => zero i (Finset.mem_insert_of_mem hi)))

theorem BundleSection.linearCombination_avoids {k : Type} [Field k] (π : Y ⟶ Spec (.of k))
    {B : Cocycle U} {J : Type} [Fintype J] (s : J → BundleSection B) (a : J → k)
    (y : Y) (vanish : ∀ j, y ∉ (s j).nonvanishing) :
    y ∉ (BundleSection.linearCombination π s a).nonvanishing := by
  intro mem
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp mem
  apply basicOpen_sum_avoids Finset.univ _ _ hi
  intro j _ h
  rw [Y.basicOpen_mul] at h
  exact vanish j (Opens.mem_iSup.mpr ⟨i,h.2⟩)

private theorem exists_closed_off_finite_fibre {Z : Set (baseExt A)}
    (cl : IsClosed Z) (irred : IsIrreducible Z) (positive : ¬ Z.Subsingleton)
    (k : ℕ) (d : FirstLevel A p) :
    ∃ z ∈ Z, IsClosed {z} ∧ affineMap A (p^k) 0 z ≠ evaluate A 0 := by
  let f := affineMap A (p^k) 0
  let S := f ⁻¹' ({evaluate A 0} : Set (baseExt A))
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  have nsub : ¬ Z ⊆ S := by
    intro sub
    have finite : Z.Finite := (closed_fibre A d k 0).subset sub
    have hf : (id '' Z).Finite := finite.image id
    have eq := subsingleton_image_closure_of_finite_of_isPreirreducible
      cl.isLocallyClosed irred.isPreirreducible continuous_id IsClosedMap.id hf
    exact positive (by simpa only [cl.closure_eq, Set.image_id] using eq)
  have nonempty : (Z ∩ Sᶜ).Nonempty := by
    obtain ⟨z,hz,hn⟩ := Set.not_subset.mp nsub
    exact ⟨z,hz,hn⟩
  have clS : IsClosed S := (closed_eval A 0).preimage f.continuous
  obtain ⟨z,⟨hz,neq⟩,closed⟩ := nonempty_inter_closedPoints nonempty
    (cl.isLocallyClosed.inter clS.isOpen_compl.isLocallyClosed)
  exact ⟨z,hz,closed,neq⟩

/-- A finite system of hyperplanes through the origin that separates it
from all other closed points yields one cut avoiding every specified curve.
The pullback still contains the whole torsion fibre. -/
theorem multiplication_cut_avoids_components (d : FirstLevel A p)
    {I J K : Type} [Fintype J] [Finite K] {U : I → (baseExt A).Opens}
    {B : Cocycle U} (s : J → BundleSection B) (cover : ⊤ ≤ iSup U)
    (origin : ∀ j, evaluate A 0 ∉ (s j).nonvanishing)
    (separates : ∀ y : baseExt A, IsClosed {y} → y ≠ evaluate A 0 →
      ∃ j, y ∈ (s j).nonvanishing)
    (k : ℕ) (Z : K → Set (baseExt A)) (closed : ∀ i, IsClosed (Z i))
    (irreducible : ∀ i, IsIrreducible (Z i)) (curves : ∀ i, ¬ (Z i).Subsingleton) :
    ∃ q : BundleSection B,
      (∀ x : traceSurfaceTorsion (p := p) A k,
        affineMap A (p^k) 0 (evaluate A x.val) ∉ q.nonvanishing) ∧
      ∀ i, ∃ z ∈ Z i, affineMap A (p^k) 0 z ∈ q.nonvanishing := by
  let f := affineMap A (p^k) 0
  have : IsFinite f := multiplication_finite A d k
  choose z mz cz nz using fun i => exists_closed_off_finite_fibre A (closed i)
    (irreducible i) (curves i) k d
  have pointClosed (i : K) : IsClosed {f (z i)} := by
    simpa only [Set.image_singleton] using f.isClosedMap _ (cz i)
  choose j hj using fun i => separates (f (z i)) (pointClosed i) (nz i)
  have chart (i : K) : ∃ c, f (z i) ∈ U c :=
    Opens.mem_iSup.mp (cover (show f (z i) ∈ (⊤ : (baseExt A).Opens) from trivial))
  choose c hc using chart
  let y (i : K) : U (c i) := ⟨f (z i),hc i⟩
  have eval (i : K) : ∃ j, (y i).val ∈ (baseExt A).basicOpen ((s j).value (c i)) := by
    refine ⟨j i,?_⟩
    rw [← (s (j i)).nonvanishing_inf]
    exact ⟨hj i,hc i⟩
  obtain ⟨w,hw⟩ := BundleSection.exists_nonvanishing (projection A) s c y eval
  let q := BundleSection.linearCombination (projection A) s w
  have h0 : evaluate A 0 ∉ q.nonvanishing :=
    BundleSection.linearCombination_avoids (projection A) s w _ origin
  refine ⟨q,fun x => ?_,fun i => ⟨z i,mz i,?_⟩⟩
  · rw [affine_on_point, add_zero, show p^k • x.val = 0 from x.property]
    exact h0
  · exact Opens.mem_iSup.mpr ⟨c i,hw i⟩

end LineBundleFrames

section CurveSupport

variable {T : Type} [TopologicalSpace T] [IrreducibleSpace T] [NoetherianSpace T] [JacobsonSpace T]

/-- A proper closed subset of a noetherian irreducible Jacobson curve
is finite. In particular the cut of a curve avoided at one point is proper. -/
theorem finite_of_proper_closed_on_curve (dim : topologicalKrullDim T ≤ 1) {S : Set T}
    (cl : IsClosed S) (proper : S ≠ Set.univ) : S.Finite := by
  have closedEmbed : Topology.IsClosedEmbedding (Subtype.val : S → T) := cl.isClosedEmbedding_subtypeVal
  have componentFinite (C : Set S) (hc : C ∈ irreducibleComponents S) : C.Finite := by
    let Z := (Subtype.val : S → T) '' C
    have ir : IsIrreducible Z := hc.1.image _ continuous_subtype_val.continuousOn
    have closedZ : IsClosed Z := closedEmbed.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hc)
    obtain ⟨z,hz,hclosed⟩ := nonempty_inter_closedPoints ir.nonempty closedZ.isLocallyClosed
    let C₁ : IrreducibleCloseds T := ⟨Z,ir,closedZ⟩
    let P : IrreducibleCloseds T := ⟨{z},isIrreducible_singleton,hclosed⟩
    have min : IsMin C₁ := by
      rcases Order.krullDim_le_one_iff.mp dim C₁ with h | h
      · exact h
      · let T₁ : IrreducibleCloseds T := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ T,isClosed_univ⟩
        have le : C₁ ≤ T₁ := Set.subset_univ _
        have ge : T₁ ≤ C₁ := h le
        exfalso
        apply proper
        exact Set.eq_univ_of_univ_subset (Set.Subset.trans ge (by
          rintro _ ⟨v,_,rfl⟩
          exact v.property))
    have eq : C₁ = P := le_antisymm (min (Set.singleton_subset_iff.mpr hz)) (Set.singleton_subset_iff.mpr hz)
    have fin : Z.Finite := by
      change ((C₁ : Set T)).Finite
      rw [eq]
      exact Set.finite_singleton _
    exact (Set.finite_image_iff Subtype.val_injective.injOn).mp fin
  have fin : (⋃₀ irreducibleComponents S : Set S).Finite :=
    NoetherianSpace.finite_irreducibleComponents.sUnion componentFinite
  rw [sUnion_irreducibleComponents] at fin
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp fin)

end CurveSupport

namespace LineBundleFrames

section TraceEigenspace

/-- The same axis character, in scalar units on the geometric base. -/
def traceAxisUnit (W : Four ℤ_[p]) (i : Index) (k : ℕ) :
    Multiplicative (traceSurfaceTorsion (p := p) A k) →* Closureˣ :=
  (rootsOfUnity (p^k) Closure).subtype.comp (AddMonoidHom.toMultiplicative (traceAxisRoot A d W i k))

variable {A}

private abbrev traceDeckOpen (k : ℕ) (V : (baseExt A).Opens) := multiplicationChart (p^k) V
private abbrev traceDeckBase (k : ℕ) (V : (baseExt A).Opens) :=
  (traceDeckOpen (p := p) k V).ι ≫ projection A

private abbrev traceDeckMove (k : ℕ) (V : (baseExt A).Opens)
    (u : traceSurfaceTorsion (p := p) A k) :=
  multiplicationChartDeck (p^k) V u.val u.property

private abbrev traceDeckPull (k : ℕ) (V : (baseExt A).Opens)
    (u : traceSurfaceTorsion (p := p) A k) := (traceDeckMove k V u).appTop.hom

private abbrev traceDeckScalar (k : ℕ) (V : (baseExt A).Opens) :=
  (((Scheme.ΓSpecIso (.of Closure)).inv ≫ (traceDeckBase (p := p) k V).appTop).hom)

omit [Fact p.Prime] in
private theorem traceDeckPull_add (k : ℕ) (V : (baseExt A).Opens)
    (x y : traceSurfaceTorsion (p := p) A k)
    (r : Γ((traceDeckOpen (p := p) k V).toScheme,⊤)) :
    traceDeckPull k V x (traceDeckPull k V y r) = traceDeckPull k V (x+y) r := by
  have e : traceDeckMove k V x ≫ traceDeckMove k V y = traceDeckMove k V (x+y) :=
    chart_add A x.val y.val _ _ _
  change ((traceDeckMove k V y).appTop ≫ (traceDeckMove k V x).appTop) r = _
  rw [← Scheme.Hom.comp_appTop, e]

omit [Fact p.Prime] in
private theorem traceDeckPull_scalar (k : ℕ) (V : (baseExt A).Opens)
    (u : traceSurfaceTorsion (p := p) A k) (c : Closure) :
    traceDeckPull k V u (traceDeckScalar (p := p) k V c) = traceDeckScalar (p := p) k V c := by
  let q := traceDeckBase (p := p) k V
  have e : traceDeckMove k V u ≫ q = q := chart_over A u.val _
  change ((q.appTop ≫ (traceDeckMove k V u).appTop) ((Scheme.ΓSpecIso (.of Closure)).inv c)) =
    q.appTop ((Scheme.ΓSpecIso (.of Closure)).inv c)
  rw [← Scheme.Hom.comp_appTop, e]

variable (A)

/-- The character-weighted deck sum on the actual affine multiplication cover. -/
def traceAxisEigenSection (W : Four ℤ_[p]) (i : Index) (k : ℕ) (V : (baseExt A).Opens)
    [Fintype (traceSurfaceTorsion (p := p) A k)]
    (s : Γ((traceDeckOpen (p := p) k V).toScheme,⊤)) : Γ((traceDeckOpen (p := p) k V).toScheme,⊤) :=
  ∑ u : traceSurfaceTorsion (p := p) A k,
    traceDeckScalar (p := p) k V ((traceAxisUnit A d W i k (Multiplicative.ofAdd u))⁻¹ : Closureˣ).val *
      traceDeckPull k V u s

theorem traceAxisEigenSection_translate (W : Four ℤ_[p]) (i : Index) (k : ℕ) (V : (baseExt A).Opens)
    [Fintype (traceSurfaceTorsion (p := p) A k)]
    (s : Γ((traceDeckOpen (p := p) k V).toScheme,⊤)) (y : traceSurfaceTorsion (p := p) A k) :
    traceDeckPull k V y (traceAxisEigenSection A d W i k V s) =
      traceDeckScalar (p := p) k V (traceAxisUnit A d W i k (Multiplicative.ofAdd y)).val *
      traceAxisEigenSection A d W i k V s := by
  let χ := traceAxisUnit A d W i k
  let sc := traceDeckScalar (p := p) k V
  let F (z : traceSurfaceTorsion (p := p) A k) :=
    sc ((χ (Multiplicative.ofAdd z))⁻¹ : Closureˣ).val * traceDeckPull k V z s
  have coeff (u : traceSurfaceTorsion (p := p) A k) :
      (χ (Multiplicative.ofAdd y)).val * ((χ (Multiplicative.ofAdd (y+u)))⁻¹ : Closureˣ).val =
        ((χ (Multiplicative.ofAdd u))⁻¹ : Closureˣ).val := by
    have eq : χ (Multiplicative.ofAdd y) * (χ (Multiplicative.ofAdd (y+u)))⁻¹ =
        (χ (Multiplicative.ofAdd u))⁻¹ := by
      rw [show Multiplicative.ofAdd (y+u) = Multiplicative.ofAdd y * Multiplicative.ofAdd u from rfl,
        map_mul, _root_.mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    exact congrArg Units.val eq
  unfold traceAxisEigenSection
  simp only [map_sum, map_mul, traceDeckPull_add]
  change (∑ u, traceDeckPull k V y (sc ((χ (Multiplicative.ofAdd u))⁻¹ : Closureˣ).val) *
      traceDeckPull k V (y+u) s) =
    sc (χ (Multiplicative.ofAdd y)).val * ∑ z, F z
  calc
    _ = ∑ u, sc ((χ (Multiplicative.ofAdd u))⁻¹ : Closureˣ).val * traceDeckPull k V (y+u) s := by
      apply Finset.sum_congr rfl
      intro u _
      exact congrArg (· * traceDeckPull k V (y+u) s) (traceDeckPull_scalar k V y _)
    _ = ∑ u, sc (χ (Multiplicative.ofAdd y)).val * F (y+u) := by
      apply Finset.sum_congr rfl
      intro u _
      dsimp only [F]
      rw [← mul_assoc, ← map_mul, coeff]
    _ = sc (χ (Multiplicative.ofAdd y)).val * ∑ z, F z := by
      rw [← Finset.mul_sum]
      exact congrArg (_ * ·) (Equiv.sum_comp (Equiv.addLeft y) F)

omit [Fact p.Prime] in
private theorem traceDeckPoint_into (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x : traceSurfaceTorsion (p := p) A k) :
    Set.range (liftPoint A x.val) ⊆ Set.range (traceDeckOpen (p := p) k V).ι := by
  rintro _ ⟨q,rfl⟩
  have e : q = IsLocalRing.closedPoint Closure := Subsingleton.elim _ _
  rw [e]
  have mem : evaluate A x.val ∈ traceDeckOpen (p := p) k V := by
    change affineMap A (p^k) 0 (evaluate A x.val) ∈ V
    rw [affine_on_point, add_zero, show p^k • x.val = 0 from x.property]
    exact h₀
  exact ⟨⟨_,mem⟩,rfl⟩

private abbrev traceDeckPoint (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x : traceSurfaceTorsion (p := p) A k) :=
  IsOpenImmersion.lift (traceDeckOpen (p := p) k V).ι (liftPoint A x.val)
    (traceDeckPoint_into A k V h₀ x)

omit [Fact p.Prime] in
private theorem traceDeckPoint_fac (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x : traceSurfaceTorsion (p := p) A k) :
    traceDeckPoint A k V h₀ x ≫ (traceDeckOpen (p := p) k V).ι = liftPoint A x.val :=
  IsOpenImmersion.lift_fac _ _ _

private abbrev traceDeckEval (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x : traceSurfaceTorsion (p := p) A k) :=
  (((traceDeckPoint A k V h₀ x).appTop ≫ (Scheme.ΓSpecIso (.of Closure)).hom).hom)

private theorem traceDeckEval_translate (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x y : traceSurfaceTorsion (p := p) A k) (s : Γ((traceDeckOpen (p := p) k V).toScheme,⊤)) :
    traceDeckEval A k V h₀ x (traceDeckPull k V y s) = traceDeckEval A k V h₀ (x+y) s := by
  let T := traceDeckOpen (p := p) k V
  let a := traceDeckPoint A k V h₀ x
  let f := traceDeckMove k V y
  have e : a ≫ f = traceDeckPoint A k V h₀ (x+y) := by
    apply (cancel_mono T.ι).mp
    rw [Category.assoc, show f ≫ T.ι = T.ι ≫ translateG A y.val from Scheme.Hom.resLE_comp_ι _ _,
      ← Category.assoc, traceDeckPoint_fac, traceDeckPoint_fac]
    change liftPoint A x.val ≫ affineMap A 1 y.val = liftPoint A (x.val + y.val)
    rw [affine_eval, one_smul]
  change ((f.appTop ≫ a.appTop) ≫ (Scheme.ΓSpecIso (.of Closure)).hom) s = _
  rw [← Scheme.Hom.comp_appTop, e]

private theorem traceDeckEval_scalar (k : ℕ) (V : (baseExt A).Opens) (h₀ : evaluate A 0 ∈ V)
    (x : traceSurfaceTorsion (p := p) A k) (c : Closure) :
    traceDeckEval A k V h₀ x (traceDeckScalar (p := p) k V c) = c := by
  let q := traceDeckBase (p := p) k V
  let a := traceDeckPoint A k V h₀ x
  have e : a ≫ q = 𝟙 _ := by
    rw [show q = (traceDeckOpen (p := p) k V).ι ≫ projection A from rfl,
      ← Category.assoc, traceDeckPoint_fac, lift_snd]
  change (((Scheme.ΓSpecIso (.of Closure)).inv ≫ (q.appTop ≫ a.appTop)) ≫
    (Scheme.ΓSpecIso (.of Closure)).hom) c = c
  rw [← Scheme.Hom.comp_appTop, e, Scheme.Hom.id_appTop, Category.comp_id, Iso.inv_hom_id]
  rfl

private theorem traceDeckEval_peak (d : FirstLevel A p) (k : ℕ) (V : (baseExt A).Opens)
    (affine : IsAffineOpen V) (h₀ : evaluate A 0 ∈ V)
    [Fintype (traceSurfaceTorsion (p := p) A k)] :
    ∃ h : Γ((traceDeckOpen (p := p) k V).toScheme,⊤),
      traceDeckEval A k V h₀ 0 h = 1 ∧
      ∀ u : traceSurfaceTorsion (p := p) A k, u ≠ 0 → traceDeckEval A k V h₀ u h = 0 := by
  classical
  let U := traceDeckOpen (p := p) k V
  let T := U.toScheme
  let a (u : traceSurfaceTorsion (p := p) A k) : T :=
    traceDeckPoint A k V h₀ u (IsLocalRing.closedPoint Closure)
  have image (u : traceSurfaceTorsion (p := p) A k) : U.ι (a u) = evaluate A u.val :=
    congrArg (fun g : Spec (.of Closure) ⟶ baseExt A => g (IsLocalRing.closedPoint Closure))
      (traceDeckPoint_fac A k V h₀ u)
  have : IsFinite (affineMap A (p^k) 0) := multiplication_finite A d k
  have hU : IsAffineOpen U := affine.preimage _
  have : IsAffine T := hU
  let R := (Finset.univ : Finset (traceSurfaceTorsion (p := p) A k)).erase 0
  have chooseSection (u : traceSurfaceTorsion (p := p) A k) (hu : u ∈ R) :
      ∃ g : Γ(T,⊤), traceDeckEval A k V h₀ 0 g ≠ 0 ∧ traceDeckEval A k V h₀ u g = 0 := by
    let O : T.Opens := ⟨(U.ι ⁻¹' {evaluate A u.val})ᶜ,
      ((closed_eval A u.val).preimage U.ι.continuous).isOpen_compl⟩
    have ne : a 0 ∈ O := by
      intro h
      have same : U.ι (a 0) = evaluate A u.val := h
      rw [image] at same
      exact (Finset.mem_erase.mp hu).1 (Subtype.ext ((eval_inj A same).symm))
    obtain ⟨g,le,hg⟩ := (isAffineOpen_top T).exists_basicOpen_le
      (⟨a 0,ne⟩ : O) (show a 0 ∈ (⊤ : T.Opens) from trivial)
    have zero : a u ∉ T.basicOpen g := fun h => le h (image u)
    have atPoint (v : traceSurfaceTorsion (p := p) A k) :
        traceDeckEval A k V h₀ v g = 0 ↔ a v ∉ T.basicOpen g := by
      let b := traceDeckPoint A k V h₀ v
      have h : ⊤ ≤ b ⁻¹ᵁ ⊤ := by rw [Scheme.Hom.preimage_top]
      exact sectionAt_eq_zero_iff b h g
    refine ⟨g,?_,?_⟩
    · intro h
      exact (atPoint 0).mp h hg
    · exact (atPoint u).mpr zero
  choose g nonzero zero using fun u : R => chooseSection u.val u.property
  let h := ∏ u : R, traceDeckScalar (p := p) k V (traceDeckEval A k V h₀ 0 (g u))⁻¹ * g u
  refine ⟨h,?_,fun u hu => ?_⟩
  · simp only [h,map_prod,map_mul]
    apply Finset.prod_eq_one
    intro u _
    rw [traceDeckEval_scalar]
    exact inv_mul_cancel₀ (nonzero u)
  · simp only [h,map_prod,map_mul]
    let v : R := ⟨u,Finset.mem_erase.mpr ⟨hu,Finset.mem_univ u⟩⟩
    apply Finset.prod_eq_zero (i := v) (Finset.mem_univ v)
    rw [zero v, mul_zero]

/-- A regular eigenfunction on the affine cover is normalized at the origin. -/
theorem traceAxisEigenSection_exists (W : Four ℤ_[p]) (i : Index) (k : ℕ) (V : (baseExt A).Opens)
    (affine : IsAffineOpen V) (h₀ : evaluate A 0 ∈ V) :
    ∃ s : Γ((traceDeckOpen (p := p) k V).toScheme,⊤),
      traceDeckEval A k V h₀ 0 s = 1 ∧
      ∀ u : traceSurfaceTorsion (p := p) A k,
        traceDeckPull k V u s = traceDeckScalar (p := p) k V
          (traceAxisUnit A d W i k (Multiplicative.ofAdd u)).val * s := by
  classical
  have : Finite (traceSurfaceTorsion (p := p) A k) := Set.finite_coe_iff.mpr (torsion_levels A d k)
  let := Fintype.ofFinite (traceSurfaceTorsion (p := p) A k)
  obtain ⟨s,one,zero⟩ := traceDeckEval_peak A d k V affine h₀
  refine ⟨traceAxisEigenSection A d W i k V s,?_,traceAxisEigenSection_translate A d W i k V s⟩
  unfold traceAxisEigenSection
  rw [map_sum, Finset.sum_eq_single (0 : traceSurfaceTorsion (p := p) A k)]
  · rw [map_mul, traceDeckEval_scalar, traceDeckEval_translate, zero_add, one, mul_one]
    change ((traceAxisUnit A d W i k 1)⁻¹ : Closureˣ).val = 1
    rw [map_one, inv_one]
    rfl
  · intro u _ neq
    rw [map_mul, traceDeckEval_translate, zero_add, zero u neq, mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The normalized eigenfunction on the affine cover takes exactly the
prescribed root values on the entire surface torsion fibre. -/
theorem traceAxisEigenSection_represents (W : Four ℤ_[p]) (i : Index) (k : ℕ) (V : (baseExt A).Opens)
    (affine : IsAffineOpen V) (h₀ : evaluate A 0 ∈ V) :
    ∃ s : Γ((traceDeckOpen (p := p) k V).toScheme,⊤),
      ∀ u : traceSurfaceTorsion (p := p) A k,
        traceDeckEval A k V h₀ u s = (traceAxisRoot A d W i k u).toMul.val := by
  obtain ⟨s,one,law⟩ := traceAxisEigenSection_exists A d W i k V affine h₀
  refine ⟨s,fun u => ?_⟩
  have eval := congrArg (traceDeckEval A k V h₀ 0) (law u)
  rw [traceDeckEval_translate, zero_add, map_mul, traceDeckEval_scalar, one, mul_one] at eval
  exact eval

end TraceEigenspace
 
end LineBundleFrames

namespace LineBundleFrames

/-- On the surface, one multiplication pullback cuts a finite set on
each indexed curve and still contains all points of the torsion fibre. -/
theorem multiplication_cut_finite_on_curves (d : FirstLevel A p)
    {I J K : Type} [Fintype J] [Finite K] {U : I → (baseExt A).Opens}
    {B : Cocycle U} (s : J → BundleSection B) (cover : ⊤ ≤ iSup U)
    (origin : ∀ j, evaluate A 0 ∉ (s j).nonvanishing)
    (separates : ∀ y : baseExt A, IsClosed {y} → y ≠ evaluate A 0 →
      ∃ j, y ∈ (s j).nonvanishing)
    (k : ℕ) (Z : K → Set (baseExt A)) (closed : ∀ i, IsClosed (Z i))
    (irreducible : ∀ i, IsIrreducible (Z i)) (curves : ∀ i, ¬ (Z i).Subsingleton)
    (dim : ∀ i, topologicalKrullDim (Z i) ≤ 1) :
    ∃ q : BundleSection B,
      (∀ x : traceSurfaceTorsion (p := p) A k,
        affineMap A (p^k) 0 (evaluate A x.val) ∉ q.nonvanishing) ∧
      ∀ i, {z ∈ Z i | affineMap A (p^k) 0 z ∉ q.nonvanishing}.Finite := by
  obtain ⟨q, hq, cuts⟩ := multiplication_cut_avoids_components A d s cover origin separates k
    Z closed irreducible curves
  refine ⟨q,hq,fun i => ?_⟩
  have : JacobsonSpace (baseExt A) := LocallyOfFiniteType.jacobsonSpace (projection A)
  have : IsLocallyNoetherian (baseExt A) := LocallyOfFiniteType.isLocallyNoetherian (projection A)
  have : CompactSpace (baseExt A) := QuasiCompact.compactSpace_of_compactSpace (projection A)
  have : IsNoetherian (baseExt A) := ⟨⟩
  have : NoetherianSpace (baseExt A) := inferInstance
  have : IrreducibleSpace (Z i) := isIrreducible_iff_irreducibleSpace.mp (irreducible i)
  have : JacobsonSpace (Z i) :=
    JacobsonSpace.of_isClosedEmbedding (closed i).isClosedEmbedding_subtypeVal
  have : NoetherianSpace (Z i) := inferInstance
  let S : Set (Z i) := {z | affineMap A (p^k) 0 z.val ∉ q.nonvanishing}
  have cl : IsClosed S :=
    q.nonvanishing.isOpen.isClosed_compl.preimage ((affineMap A (p^k) 0).continuous.comp continuous_subtype_val)
  have ne : S ≠ Set.univ := by
    obtain ⟨z,hz,hq⟩ := cuts i
    intro e
    have mem : (⟨z,hz⟩ : Z i) ∈ S := e ▸ Set.mem_univ _
    exact mem hq
  have fin := (finite_of_proper_closed_on_curve (dim i) cl ne).image Subtype.val
  exact fin.subset (fun _ h => ⟨⟨_,h.1⟩,h.2,rfl⟩)

end LineBundleFrames

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
