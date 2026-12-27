/- Ravel Project, various models
The normalized actions of actual geometric returns on the original
tower. Integer matrices preserving the target kernel descend before
any reading of a trace or a stable quotient. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceReturn
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterReturn

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti Matrix MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis H
local notation "Q" => projectOrbit A d.basis H
local notation "q" => forwardOver A d H
local notation "Y" => principalOrbit A d
local notation "P" => totalObject A
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H

private def matrixRows {G : Type*} [AddCommGroup G] (E : Four ℤ) :
    (Index → G) →+ (Index → G) where
  toFun x i := ∑ j, E i j • x j
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp [smul_add,Finset.sum_add_distrib]

private theorem matrixRows_natural {G G' : Type*} [AddCommGroup G] [AddCommGroup G']
    (E : Four ℤ) (f : G →+ G') (x : Index → G) :
    (fun i => f (matrixRows E x i)) = matrixRows E (fun i => f (x i)) := by
  funext i
  simp [matrixRows]

/-- An integral matrix acts by the actual group operations on the
original fourfold. -/
def towerMatrixMap (E : Four ℤ) : (P) ⟶ (P) :=
  (sourceCoords A (P)).symm (matrixRows E (sourceCoords A (P) (𝟙 _)))

theorem towerMatrixMap_read {T : ClosedVariety} (E : Four ℤ) (x : T ⟶ (P)) :
    sourceCoords A T (x ≫ towerMatrixMap A E) =
      matrixRows E (sourceCoords A T x) := by
  have id := read_pull A x (𝟙 (P))
  rw [Category.comp_id] at id
  rw [read_pull, towerMatrixMap, Equiv.apply_symm_apply, id]
  let f : Additive (rationalTest (P) ⟶ A) →+ Additive (rationalTest T ⟶ A) :=
    { toFun := fun y => Additive.ofMul (testMap x ≫ y.toMul)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
      map_add' := fun y z => congrArg Additive.ofMul (MonObj.comp_mul _ _ _) }
  exact matrixRows_natural E f _

private theorem towerMatrixMap_mul {T : ClosedVariety} (E : Four ℤ) (x y : T ⟶ (P)) :
    (x*y) ≫ towerMatrixMap A E = (x ≫ towerMatrixMap A E)*(y ≫ towerMatrixMap A E) := by
  apply (sourceCoords A T).injective
  rw [towerMatrixMap_read, tuple_mul, plusFour, Equiv.apply_symm_apply, map_add,
    tuple_mul, plusFour, Equiv.apply_symm_apply, towerMatrixMap_read, towerMatrixMap_read]

instance towerMatrixMap_hom (E : Four ℤ) : IsMonHom (towerMatrixMap A E) := by
  apply group_map_test
  have e := towerMatrixMap_mul A E (fst (P) (P)) (snd (P) (P))
  simpa only [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp, ← lift_map] using e

theorem towerMatrixMap_ordered (E : Four ℤ) (x : Quad A) :
    orderedPoint A x ≫ towerMatrixMap A E = orderedPoint A (integerTupleMap A E x) := by
  apply (sourceCoords A closedOrigin).injective
  rw [towerMatrixMap_read]
  funext i
  have u (z : Quad A) (j : Index) :
      sourceCoords A closedOrigin (orderedPoint A z) j = z j :=
    congrArg Additive.ofMul (Over.OverMorphism.ext (read_ordered A z j))
  rw [u]
  change (∑ j, E i j • sourceCoords A closedOrigin (orderedPoint A x) j) = ∑ j, E i j • x j
  simp only [u]

private theorem towerMatrixMap_shift {T : ClosedVariety} (E : Four ℤ) (m : ℕ)
    (v : T ⟶ (P)) (g : (K) m) (g' : (K) m) (eq : g'.val = integerTupleMap A E g.val) :
    (v ≫ shiftOver A d H m g) ≫ towerMatrixMap A E =
      (v ≫ towerMatrixMap A E) ≫ shiftOver A d H m g' := by
  apply (sourceCoords A T).injective
  rw [towerMatrixMap_read, read_shift, map_add, read_shift, towerMatrixMap_read, eq]
  congr 1
  let f : Points A →+ Additive (rationalTest T ⟶ A) :=
    { toFun := fun x => Additive.ofMul (testBase T ≫ x.toMul)
      map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
      map_add' := fun x y => congrArg Additive.ofMul (MonObj.comp_mul _ _ _) }
  exact (matrixRows_natural E f g.val).symm

/-- An integer matrix preserving the actual target orbit kernel
descends to an endomorphism at that depth. -/
theorem towerMatrixMap_descends (E : Four ℤ) (m : ℕ)
    (pres : ∀ x ∈ (K) m, integerTupleMap A E x ∈ (K) m) :
    ∃ g : (Y) m ⟶ (Y) m, IsMonHom g ∧ (q) m ≫ g = towerMatrixMap A E ≫ (q) m := by
  have ex : ∃ g : (Y) m ⟶ (Y) m, (q) m ≫ g = towerMatrixMap A E ≫ (q) m := by
    apply descend_over
    intro T x y eq
    apply test_shift A d H m x y eq
    intro U z g h
    let g' : (K) m := ⟨integerTupleMap A E g.val, pres _ g.property⟩
    simp only [← Category.assoc] at h ⊢
    rw [h, towerMatrixMap_shift A d E m (z ≫ y) g g' rfl, shift_cancel]
  obtain ⟨g,hg⟩ := ex
  refine ⟨g,group_map_test g ?_,hg⟩
  have flat : Flat ((q) m).left := global_flat A d H m
  have fin : IsFinite ((q) m).left := global_finite A d H m
  have onto : Surjective ((q) m).left := ⟨global_onto A d H m⟩
  obtain ⟨ff,fi,fs⟩ := tensor_cover ((q) m) ((q) m) flat flat fin fin onto onto
  have : EffectiveEpi (((q) m) ⊗ₘ ((q) m)).left := inferInstance
  have : Epi (((q) m) ⊗ₘ ((q) m)) := Over.epi_of_epi_left _
  apply (cancel_epi (((q) m) ⊗ₘ ((q) m))).mp
  calc
    _ = μ[(P)] ≫ (towerMatrixMap A E ≫ (q) m) := by
      rw [← Category.assoc,← IsMonHom.mul_hom ((q) m),Category.assoc,hg]
    _ = _ := by
      rw [IsMonHom.mul_hom (towerMatrixMap A E ≫ (q) m), ← hg,
        ← Category.assoc,tensorHom_comp_tensorHom]

omit [GrpObj A] in
private theorem towerMap_eq_of_points {T : ClosedVariety} [IsSeparated T.hom] [LocallyOfFiniteType T.hom]
    (f g : (P) ⟶ T) (same : ∀ x : Quad A, orderedPoint A x ≫ f = orderedPoint A x ≫ g) :
    f = g := by
  have : IsIntegral (totalSpace A) := total_integral A
  have ft : LocallyOfFiniteType (f.left ≫ T.hom) :=
    f.w.symm ▸ inferInstanceAs (LocallyOfFiniteType (totalBase A))
  apply Over.OverMorphism.ext
  apply ext_of_apply_eq T.hom Set.univ isOpen_univ.isLocallyClosed dense_univ
  · intro x _ hx
    let s := pointOfClosedPoint (totalBase A) x hx
    let z : closedOrigin ⟶ (P) := Over.homMk s (pointOfClosedPoint_comp _ _ _)
    obtain ⟨y,hy⟩ := ordered_surj A z
    have e := congrArg (fun a : closedOrigin ⟶ T => a.left (IsLocalRing.closedPoint Closure))
      (hy ▸ same y)
    have ex : s (IsLocalRing.closedPoint Closure) = x := pointOfClosedPoint_apply _ x hx _
    change f.left (s (IsLocalRing.closedPoint Closure)) =
      g.left (s (IsLocalRing.closedPoint Closure)) at e
    rwa [ex] at e
  · exact f.w.trans g.w.symm

private theorem quotientReading_eval_for_trace {n m : ℕ} (f : (Y) n ⟶ (Y) m)
    [IsMonHom f] (x : orbitQuotient A d.basis H n) :
    (geometricGroupEquiv A d H m (quotientReading A d f x)).toMul =
      (geometricGroupEquiv A d H n x).toMul ≫ f :=
  congrArg Additive.toMul ((geometricGroupEquiv A d H m).apply_symm_apply _)

private theorem normalized_preserves_kernel (m j : ℕ) (f : (Y) (m+j) ⟶ (Y) m)
    [IsMonHom f] (E : Four ℤ)
    (hE : ∀ x : Quad A, quotientReading A d f ((Q) (m+j) x) =
      (Q) m (p^j • integerTupleMap A E x)) :
    ∀ x ∈ (K) m, integerTupleMap A E x ∈ (K) m := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (depth_drop A d m j x).mp hx
  have e := hE y
  rw [(project_zero A d.basis H _ _).mpr hy,map_zero,← map_nsmul] at e
  exact (project_zero A d.basis H _ _).mp e.symm

/-- Every actual backward homomorphism is the canonical return followed
by an integral endomorphism at the fixed target. -/
theorem backward_return_factors_at_target (sc : scalarEndomorphisms A) (m j : ℕ)
    (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    ∃ (E : Four ℤ) (g : (Y) m ⟶ (Y) m), IsMonHom g ∧
      (q) m ≫ g = towerMatrixMap A E ≫ (q) m ∧ f = backward A d m j ≫ g := by
  obtain ⟨E,hE⟩ := backward_return_normalized_matrix A d sc m j f
  obtain ⟨g,hg,comm⟩ := towerMatrixMap_descends A d E m (normalized_preserves_kernel A d m j f E hE)
  let := hg
  refine ⟨E,g,hg,comm,?_⟩
  have : EffectiveEpi ((q) (m+j)).left := quotient_effective A d H (m+j)
  have : Epi ((q) (m+j)) := Over.epi_of_epi_left _
  apply (cancel_epi ((q) (m+j))).mp
  have : IsProper ((Y) m).hom := orbit_proper A d H m
  apply towerMap_eq_of_points A
  intro x
  have eMap (x : Quad A) :
      quotientReading A d g ((Q) m x) = (Q) m (integerTupleMap A E x) := by
    apply (geometricGroupEquiv A d H m).injective
    apply Additive.toMul.injective
    rw [quotientReading_eval_for_trace]
    change (pointProjection A d H m x).toMul ≫ g =
      (pointProjection A d H m (integerTupleMap A E x)).toMul
    rw [point_projection_map,point_projection_map,Category.assoc,comm,← Category.assoc]
    change (orderedPoint A x ≫ towerMatrixMap A E) ≫ (q) m = _
    rw [towerMatrixMap_ordered]
    rfl
  have h := hE x
  rw [← map_nsmul,← eMap,← back_read] at h
  have eq := congrArg (fun z => (geometricGroupEquiv A d H m z).toMul) h
  rw [quotientReading_eval_for_trace,quotientReading_eval_for_trace,backRead,
    quotientReading_eval_for_trace] at eq
  change (pointProjection A d H (m+j) x).toMul ≫ f =
    ((pointProjection A d H (m+j) x).toMul ≫ backward A d m j) ≫ g at eq
  simp only [point_projection_map,Category.assoc] at eq ⊢
  exact eq

private theorem backward_return_reading_at_precision (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : k ≤ m) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    ∃ B : Four O, B ∈ inside D ∧ ∀ X : Four O,
      quotientReading A d f ((Q) (m+j) (matrixPoints A d.basis k X)) =
        p^j • (Q) m (matrixPoints A d.basis k (B*X)) := by
  obtain ⟨E,e⟩ := backward_return_normalized_matrix A d sc m j f
  have base : matrixPoints A d.basis m (1 : Four O) = fun i => (d.basis i).val m := by
    funext i
    have a : Tate.synth d.basis ((1 : Four O) i) = d.basis i := by
      apply d.basis.repr.injective
      ext j
      rw [synth_row,Module.Basis.repr_self]
      simp [Matrix.one_apply,Finsupp.single_apply]
    exact congrArg (fun x : Integral A p => x.val m) a
  have v := normalized_preserves_kernel A d m j f E e _ (orbit_base A d.basis H m)
  rw [← base,integerTupleMap_matrixPoints,mul_one] at v
  obtain ⟨B,hB,eq⟩ := orbit_matrix A d.basis H m _ v
  have inB : B ∈ inside D := by
    change integralCast p B ∈ (D).toSubmodule
    rwa [action_span]
  obtain ⟨Z,h⟩ := matrix_congruence A d.basis eq.symm
  refine ⟨B,inB,fun X => ?_⟩
  rw [e,integerTupleMap_matrixPoints,map_nsmul,h,add_mul,smul_mul_assoc]
  have gone : matrixPoints A d.basis k ((p : O)^m • (Z*X)) = 0 := by
    funext i
    change (Tate.synth d.basis ((p : O)^m • (Z*X) i)).val k = 0
    rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      ((addOrderOf_dvd_of_nsmul_eq_zero (Tate.torsion (Tate.synth d.basis ((Z*X) i)) k)).trans
        (pow_dvd_pow p le))
  have e' : matrixPoints A d.basis k (B*X + (p : O)^m • (Z*X)) =
      matrixPoints A d.basis k (B*X) := by
    change pointsHom A d.basis k _ = _
    rw [map_add]
    change matrixPoints A d.basis k (B*X) + matrixPoints A d.basis k ((p : O)^m • (Z*X)) = _
    rw [gone,add_zero]
  rw [e']

/-- All normalized geometric returns act through the saturated algebra
at a fixed torsion precision. The trace row acts on the right of the
matrix product in the sense `tr(W (B X)) = tr((W B) X)`. -/
theorem backward_fixed_precision_annihilator (sc : scalarEndomorphisms A)
    (m j k : ℕ) (le : k ≤ m) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    ∃ B : Four O, B ∈ inside D ∧
      (∀ X : Four O, quotientReading A d f ((Q) (m+j) (matrixPoints A d.basis k X)) =
        p^j • (Q) m (matrixPoints A d.basis k (B*X))) ∧
      ∀ W : Four O, (∀ Z : Four O, Z ∈ inside D → (W*Z).trace = 0) →
        ∀ Z : Four O, Z ∈ inside D → ((W*B)*Z).trace = 0 := by
  obtain ⟨B,hB,e⟩ := backward_return_reading_at_precision A d sc m j k le f
  refine ⟨B,hB,e,fun W ann Z hZ => ?_⟩
  rw [mul_assoc]
  exact ann _ (Subalgebra.mul_mem _ hB hZ)

/-- Composition acts on the original matrices by `B*C`, in that
order, before the fixed precision is read. -/
theorem backward_fixed_precision_composition (sc : scalarEndomorphisms A)
    (m a b k : ℕ) (le : k ≤ m)
    (f : (Y) (m+a) ⟶ (Y) m) (g : (Y) (m+a+b) ⟶ (Y) (m+a))
    [IsMonHom f] [IsMonHom g] :
    ∃ B C : Four O, B ∈ inside D ∧ C ∈ inside D ∧
      (∀ X : Four O, quotientReading A d f ((Q) (m+a) (matrixPoints A d.basis k X)) =
        p^a • (Q) m (matrixPoints A d.basis k (B*X))) ∧
      (∀ X : Four O, quotientReading A d g ((Q) (m+a+b) (matrixPoints A d.basis k X)) =
        p^b • (Q) (m+a) (matrixPoints A d.basis k (C*X))) ∧
      ∀ X : Four O, quotientReading A d (g ≫ f) ((Q) (m+a+b) (matrixPoints A d.basis k X)) =
        p^(a+b) • (Q) m (matrixPoints A d.basis k (B*C*X)) := by
  obtain ⟨B,hB,e⟩ := backward_return_reading_at_precision A d sc m a k le f
  obtain ⟨C,hC,h⟩ := backward_return_reading_at_precision A d sc (m+a) b k
    (le.trans (Nat.le_add_right m a)) g
  refine ⟨B,C,hB,hC,e,h,fun X => ?_⟩
  have comp (x : orbitQuotient A d.basis H (m+a+b)) :
      quotientReading A d (g ≫ f) x = quotientReading A d f (quotientReading A d g x) := by
    apply (geometricGroupEquiv A d H m).injective
    apply Additive.toMul.injective
    rw [quotientReading_eval_for_trace,quotientReading_eval_for_trace,
      quotientReading_eval_for_trace,Category.assoc]
  rw [comp,h,map_nsmul,e,← mul_smul,← pow_add,Nat.add_comm b a,mul_assoc]

/-- The scheme maps forming the forward and canonical backward pair
compose to multiplication by the gap's prime power. -/
theorem tower_forward_backward_multiplication (m j : ℕ) :
    matchedForward A d m j ≫ backward A d m j = (𝟙 (Y m))^(p^j) := by
  have : EffectiveEpi ((q) m).left := quotient_effective A d H m
  have : Epi ((q) m) := Over.epi_of_epi_left _
  apply (cancel_epi ((q) m)).mp
  rw [← Category.assoc, matchedForward_factor, backward_eval, MonObj.comp_pow,Category.comp_id]

/-- On the common-depth correspondence, the component label is killed
by the fixed precision leg. Its backward reading is the entire offset
from the first projection after correction. -/
theorem common_depth_component_correction (m j k : ℕ)
    (x : orbitQuotient A d.basis H (m+j)) (y : orbitQuotient A d.basis H m)
    (eq : traceForwardRead A d (m+j) k (traceForwardRead A d m j y) =
      traceForwardRead A d (m+j) k x) :
    let z := x - traceForwardRead A d m j y
    traceForwardRead A d (m+j) k z = 0 ∧
      backRead A d m j x + (y - p^j • y) = y + backRead A d m j z := by
  constructor
  · rw [map_sub,eq,sub_self]
  · rw [map_sub,traceBackward_forward]
    abel

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency true in
/-- With the precision and target fixed, variation between corrected
branches is confined to one finite geometric subgroup of the target,
uniformly over all gaps. Its stable projection is zero. -/
theorem common_depth_correction_fixed_target (m k : ℕ) :
    ∃ G : AddSubgroup (orbitQuotient A d.basis H m), Finite G ∧
      G ≤ (stableProjection A d m).ker ∧
      ∀ (j : ℕ) (x : orbitQuotient A d.basis H (m+j)) (y : orbitQuotient A d.basis H m),
        traceForwardRead A d (m+j) k (traceForwardRead A d m j y) =
          traceForwardRead A d (m+j) k x →
        backRead A d m j x + (y - p^j • y) - y ∈ G := by
  let G := ((K) (m+k)).map ((Q) m)
  refine ⟨G,Set.finite_coe_iff.mpr ((kernel_finite A d.basis H (m+k)).image _),?_,?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact AddMonoidHom.mem_ker.mpr ((stable_zero A d _).mpr ⟨m+k,hv⟩)
  · intro j x y e
    let z := x - traceForwardRead A d m j y
    let f := traceForwardRead A d (m+j) k
    change f (traceForwardRead A d m j y) = f x at e
    have zero : f z = 0 := by
      change f (x - traceForwardRead A d m j y) = 0
      rw [map_sub,e,sub_self]
    have mem : z ∈ (traceForwardRead A d (m+j) k).ker := AddMonoidHom.mem_ker.mpr zero
    rw [traceForward_ker] at mem
    obtain ⟨v,hv,ev⟩ := mem
    have h : backRead A d m j x + (y - p^j • y) = y + backRead A d m j z :=
      (common_depth_component_correction A d m j k x y e).2
    rw [h,add_sub_cancel_left,← ev,back_read]
    have hv' : v ∈ (K) ((m+k)+j) := by rwa [Nat.add_right_comm]
    exact ⟨_,(depth_drop A d (m+k) j _).mpr ⟨v,hv',rfl⟩,rfl⟩

private theorem towerMatrixMap_pow (E : Four ℤ) (n : ℕ) :
    (towerMatrixMap A E)^n = towerMatrixMap A ((n : ℤ) • E) := by
  apply (sourceCoords A (P)).injective
  rw [coords_power]
  simp only [towerMatrixMap,Equiv.apply_symm_apply]
  funext i
  change n • (∑ j, E i j • sourceCoords A (P) (𝟙 _) j) =
    ∑ j, ((n : ℤ)*E i j) • sourceCoords A (P) (𝟙 _) j
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul,natCast_zsmul]

private theorem kernel_eq_integral_words (n : ℕ) :
    (K) n = (integralWords A d.basis H).toAddSubgroup.map (pointsHom A d.basis n) := by
  apply le_antisymm
  · rw [orbitKernel,AddSubgroup.closure_le]
    rintro _ ⟨g,rfl⟩
    refine ⟨integralDual d.basis (action A) g.val⁻¹,?_,?_⟩
    · exact Submodule.subset_span ⟨g⁻¹,rfl⟩
    · change matrixPoints A d.basis n (integralDual d.basis (action A) g.val⁻¹) = _
      rw [matrix_orbit,inv_inv]
  · rintro _ ⟨X,hX,rfl⟩
    exact words_at A d.basis H n X hX

private theorem words_mul_principal {X Z : Four O}
    (hx : X ∈ integralWords A d.basis H) (hz : Z ∈ integralWords A d.basis H) :
    X*Z ∈ integralWords A d.basis H := by
  let R := (integralDual d.basis (action A)).comp (H).subtype
  let D₀ : Submonoid (Four O) :=
    { carrier := Set.range R
      one_mem' := ⟨1,map_one R⟩
      mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a*b,map_mul R a b⟩ }
  have eq : (Algebra.adjoin O (D₀ : Set (Four O))).toSubmodule = integralWords A d.basis H := by
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
    rfl
  rw [← eq] at hx hz ⊢
  exact Subalgebra.mul_mem _ hx hz

private theorem frame_integer_preserves (E : Four ℤ) (m : ℕ)
    (h : matrixPoints A d.basis m (E.map (Int.castRingHom O)) ∈ (K) m) :
    ∀ v ∈ (K) m, integerTupleMap A E v ∈ (K) m := by
  rw [kernel_eq_integral_words A d m] at h
  obtain ⟨B,hB,e⟩ := h
  change matrixPoints A d.basis m B = matrixPoints A d.basis m (E.map (Int.castRingHom O)) at e
  obtain ⟨U,eU⟩ := matrix_congruence A d.basis e.symm
  intro v hv
  rw [kernel_eq_integral_words A d m] at hv
  obtain ⟨X,hX,rfl⟩ := hv
  change integerTupleMap A E (matrixPoints A d.basis m X) ∈ (K) m
  rw [integerTupleMap_matrixPoints,eU,add_mul,smul_mul_assoc]
  change pointsHom A d.basis m (B*X + (p : O)^m • (U*X)) ∈ (K) m
  rw [map_add]
  have z : matrixPoints A d.basis 0 (U*X) = 0 :=
    funext fun i => (Tate.synth d.basis ((U*X) i)).property.1
  have z' := shift_points A d.basis (U*X) 0 m
  rw [add_zero,z] at z'
  change matrixPoints A d.basis m (B*X) + matrixPoints A d.basis m ((p : O)^m • (U*X)) ∈ (K) m
  rw [z',add_zero]
  exact words_at A d.basis H m _ (words_mul_principal A d hB hX)

private theorem frame_tuple_matrix (m : ℕ) :
    matrixPoints A d.basis m (1 : Four O) = fun i => (d.basis i).val m := by
  funext i
  have a : Tate.synth d.basis ((1 : Four O) i) = d.basis i := by
    apply d.basis.repr.injective
    ext j
    rw [synth_row,Module.Basis.repr_self]
    simp [Matrix.one_apply,Finsupp.single_apply]
  exact congrArg (fun x : Integral A p => x.val m) a

private theorem matrixPoints_division_shift (X : Four O) (m j : ℕ) :
    p^j • matrixPoints A d.basis (m+j) X = matrixPoints A d.basis m X :=
  funext fun i => Tate.drop (Tate.synth d.basis (X i)) j m

private theorem matrixPoints_pow_scalar (X : Four O) (n a : ℕ) :
    matrixPoints A d.basis n ((p : O)^a • X) = p^a • matrixPoints A d.basis n X := by
  funext i
  change (Tate.synth d.basis ((p : O)^a • X i)).val n = _
  rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
  rfl

private theorem quotientReading_comp_for_trace {n m l : ℕ}
    (f : (Y) n ⟶ (Y) m) (g : (Y) m ⟶ (Y) l) [IsMonHom f] [IsMonHom g]
    (x : orbitQuotient A d.basis H n) :
    quotientReading A d (f ≫ g) x = quotientReading A d g (quotientReading A d f x) := by
  apply (geometricGroupEquiv A d H l).injective
  apply Additive.toMul.injective
  rw [quotientReading_eval_for_trace,quotientReading_eval_for_trace,
    quotientReading_eval_for_trace,Category.assoc]

private theorem quotientReading_matrix_end (m : ℕ) (E : Four ℤ)
    (g : (Y) m ⟶ (Y) m) [IsMonHom g] (eq : (q) m ≫ g = towerMatrixMap A E ≫ (q) m)
    (x : Quad A) :
    quotientReading A d g ((Q) m x) = (Q) m (integerTupleMap A E x) := by
  apply (geometricGroupEquiv A d H m).injective
  apply Additive.toMul.injective
  rw [quotientReading_eval_for_trace]
  change (pointProjection A d H m x).toMul ≫ g =
    (pointProjection A d H m (integerTupleMap A E x)).toMul
  rw [point_projection_map,point_projection_map,Category.assoc,eq,← Category.assoc]
  change (orderedPoint A x ≫ towerMatrixMap A E) ≫ (q) m = _
  rw [towerMatrixMap_ordered]
  rfl

set_option maxHeartbeats 360000 in
/-- The absorbed ordered-frame test detects every possible division of
an actual backward map. Division by the full prime power is realized
by effective descent of the divided integral matrix. -/
theorem backward_division_of_absorbed_frame (sc : scalarEndomorphisms A)
    (m j a : ℕ) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f]
    (zero : quotientReading A d f ((Q) (m+j) (matrixPoints A d.basis (m+j+a) 1)) = 0) :
    ∃ g : (Y) (m+j) ⟶ (Y) m, IsMonHom g ∧ f = g^(p^a) := by
  obtain ⟨E,g,hg,desc,fg⟩ := backward_return_factors_at_target A d sc m j f
  let := hg
  have rf : quotientReading A d f = quotientReading A d (backward A d m j ≫ g) := by
    subst f
    rfl
  rw [rf,quotientReading_comp_for_trace] at zero
  change quotientReading A d g
    (backRead A d m j ((Q) (m+j) (matrixPoints A d.basis (m+j+a) 1))) = 0 at zero
  rw [back_read] at zero
  have drop := matrixPoints_division_shift A d (1 : Four O) (m+a) j
  rw [Nat.add_right_comm m a j] at drop
  rw [drop,quotientReading_matrix_end A d m E g desc,integerTupleMap_matrixPoints,mul_one] at zero
  have mem : matrixPoints A d.basis (m+a) (E.map (Int.castRingHom O)) ∈ (K) m :=
    (project_zero A d.basis H _ _).mp zero
  have scaled : matrixPoints A d.basis (m+a) ((p : O)^m • E.map (Int.castRingHom O)) =
      matrixPoints A d.basis (m+a) 0 := by
    rw [matrixPoints_pow_scalar,orbit_killed A d.basis H m _ mem]
    funext i
    change 0 = (Tate.synth d.basis 0).val (m+a)
    rw [map_zero]
    rfl
  obtain ⟨Z,hZ⟩ := matrix_congruence A d.basis scaled
  have div (i l : Index) : (p : ℤ)^a ∣ E i l := by
    have e : (p : O)^m * (E i l : O) = (p : O)^m * ((p : O)^a * Z i l) := by
      have h := congrFun (congrFun hZ i) l
      change (p : O)^m * (E i l : O) = 0 + (p : O)^(m+a) * Z i l at h
      rwa [zero_add,pow_add,mul_assoc] at h
    have p0 : (p : O)^m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    have e' : (E i l : O) = (p : O)^a * Z i l := mul_left_cancel₀ p0 e
    have z : PadicInt.toZModPow a ((p : O)^a) = 0 := by
      rw [← RingHom.mem_ker,PadicInt.ker_toZModPow]
      exact Ideal.subset_span rfl
    have h := congrArg (PadicInt.toZModPow a) e'
    rw [map_mul,z,zero_mul,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow] at h
    exact h
  choose entries hD using div
  let E' : Four ℤ := Matrix.of entries
  have eqE : E = ((p^a : ℕ) : ℤ) • E' := by
    ext i l
    change E i l = ((p^a : ℕ) : ℤ) * entries i l
    rw [Int.natCast_pow,hD]
  have eqMap : E.map (Int.castRingHom O) = (p : O)^a • E'.map (Int.castRingHom O) := by
    ext i l
    change (E i l : O) = (p : O)^a * (entries i l : O)
    rw [hD,Int.cast_mul,Int.cast_pow,Int.cast_natCast]
  have image : matrixPoints A d.basis m (E'.map (Int.castRingHom O)) ∈ (K) m := by
    rw [eqMap,show m+a = a+m from Nat.add_comm m a,
      shift_points A d.basis (E'.map (Int.castRingHom O)) m a] at mem
    exact mem
  obtain ⟨g',hg',desc'⟩ := towerMatrixMap_descends A d E' m
    (frame_integer_preserves A d E' m image)
  let := hg'
  have : EffectiveEpi ((q) m).left := quotient_effective A d H m
  have : Epi ((q) m) := Over.epi_of_epi_left _
  have power : g = g'^(p^a) := by
    apply (cancel_epi ((q) m)).mp
    rw [MonObj.comp_pow,desc,desc',← MonObj.pow_comp,towerMatrixMap_pow,eqE]
  refine ⟨backward A d m j ≫ g',inferInstance,?_⟩
  rw [fg,power,MonObj.comp_pow]

/-- Division by a prime power is equivalent to annihilating the full
torsion at that precision. The reverse implication uses the absorbed
frame and descends the divided matrix as a scheme morphism. -/
theorem backward_division_iff_full_torsion (sc : scalarEndomorphisms A)
    (m j a : ℕ) (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    (∃ g : (Y) (m+j) ⟶ (Y) m, IsMonHom g ∧ f = g^(p^a)) ↔
      ∀ x : orbitQuotient A d.basis H (m+j), p^a • x = 0 → quotientReading A d f x = 0 := by
  constructor
  · rintro ⟨g,hg,eq⟩ x hx
    let := hg
    let u := (geometricGroupEquiv A d H (m+j) x).toMul
    have hu : u^(p^a) = 1 := by
      have h := congrArg (fun z => (geometricGroupEquiv A d H (m+j) z).toMul) hx
      rw [map_nsmul,map_zero] at h
      exact h
    apply (geometricGroupEquiv A d H m).injective
    apply Additive.toMul.injective
    rw [quotientReading_eval_for_trace,eq,MonObj.comp_pow,← MonObj.pow_comp,hu,MonObj.one_comp,map_zero]
    rfl
  · intro kill
    apply backward_division_of_absorbed_frame A d sc m j a f
    apply kill
    rw [← map_nsmul,matrixPoints_division_shift, frame_tuple_matrix]
    exact (project_zero A d.basis H _ _).mpr (orbit_base A d.basis H (m+j))

/-- The canonical return kills the source torsion image at precision
one across a positive gap. On the absorbed summand the ordered frame
exhibits an output of exact order `p`. -/
theorem canonical_backward_p_summand_test (m j : ℕ) (hj : 0 < j) :
    (∀ v : Quad A, p • v = 0 → backRead A d m j ((Q) (m+j) v) = 0) ∧
      ∃ x : orbitQuotient A d.basis H (m+j),
        p • x = 0 ∧ ptStepK A d (m+j) 1 x = 0 ∧ addOrderOf (backRead A d m j x) = p := by
  constructor
  · intro v hv
    rw [back_read, show p^j = p^(j-1)*p by rw [← pow_succ]; congr 1; omega,
      mul_smul,hv,smul_zero,map_zero]
  · let v := matrixPoints A d.basis (m+j+1) (1 : Four O)
    refine ⟨(Q) (m+j) v,⟨?_,?_,?_⟩⟩
    · have h := matrixPoints_division_shift A d (1 : Four O) (m+j) 1
      change p^1 • v = _ at h
      rw [pow_one] at h
      rw [← map_nsmul,h,frame_tuple_matrix]
      exact (project_zero A d.basis H _ _).mpr (orbit_base A d.basis H _)
    · rw [ptStepK_mk]
      change (Q) (m+j+1) (matrixPoints A d.basis (m+j+1) (1 : Four O)) = 0
      rw [frame_tuple_matrix]
      exact (project_zero A d.basis H _ _).mpr (orbit_base A d.basis H _)
    · have h := matrixPoints_division_shift A d (1 : Four O) (m+1) j
      rw [Nat.add_right_comm m 1 j] at h
      change p^j • v = _ at h
      rw [back_read,h,frame_tuple_matrix]
      change addOrderOf ((Q) m (strand A d.basis (m+1))) = p
      simpa only [zero_add,pow_one] using frame_diagonal_order A d m 0

private theorem backRead_onto_for_degree (m j : ℕ) :
    Function.Surjective (backRead A d m j) := by
  have divide (n : ℕ) (x : Quad A) : ∃ y : Quad A, p^n • y = x := by
    induction n generalizing x with
    | zero => exact ⟨x,by simp⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih (fun i => d.divide (x i))
      refine ⟨v,?_⟩
      rw [pow_succ,mul_comm,mul_smul,hv]
      exact funext fun i => d.right (x i)
  intro x
  obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective ((K) m) x
  obtain ⟨u,hu⟩ := divide j v
  exact ⟨(Q) (m+j) u,by rw [back_read,hu]; exact hv⟩

private theorem kernel_card_of_surjective_comp
    {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    (f : U →+ V) (g : V →+ W) (onto : Function.Surjective f) :
    Nat.card (g.comp f).ker = Nat.card f.ker * Nat.card g.ker := by
  choose v hv using onto
  let r (x : (g.comp f).ker) : g.ker := ⟨f x.val,x.property⟩
  let e : (g.comp f).ker ≃ f.ker × g.ker :=
    { toFun := fun x => ⟨⟨x.val-v (r x).val,by
        change f (x.val-v (r x).val) = 0
        rw [map_sub,hv]
        exact sub_self _⟩, r x⟩
      invFun := fun y => ⟨y.1.val + v y.2.val,by
        change g (f (y.1.val + v y.2.val)) = 0
        rw [map_add, AddMonoidHom.mem_ker.mp y.1.property,hv,zero_add]
        exact AddMonoidHom.mem_ker.mp y.2.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => by
        have eq : f (y.1.val + v y.2.val) = y.2.val := by
          rw [map_add,AddMonoidHom.mem_ker.mp y.1.property,hv,zero_add]
        apply Prod.ext <;> apply Subtype.ext
        · change (y.1.val + v y.2.val)-v (f (y.1.val + v y.2.val)) = y.1.val
          rw [eq,add_sub_cancel_right]
        · exact eq }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

/-- The full kernel count of a geometric return is the canonical loss
count times the kernel count of its descended target endomorphism. -/
theorem backward_kernel_count_factor (sc : scalarEndomorphisms A) (m j : ℕ)
    (f : (Y) (m+j) ⟶ (Y) m) [IsMonHom f] :
    ∃ (E : Four ℤ) (g : (Y) m ⟶ (Y) m) (_ : IsMonHom g),
      (q) m ≫ g = towerMatrixMap A E ≫ (q) m ∧
      Nat.card (quotientReading A d f).ker = lossCount A d m j *
        Nat.card (quotientReading A d g).ker := by
  obtain ⟨E,g,hg,desc,eq⟩ := backward_return_factors_at_target A d sc m j f
  let := hg
  refine ⟨E,g,hg,desc,?_⟩
  have h : quotientReading A d f = (quotientReading A d g).comp (backRead A d m j) := by
    subst f
    apply AddMonoidHom.ext
    exact quotientReading_comp_for_trace A d (backward A d m j) g
  rw [h, kernel_card_of_surjective_comp _ _ (backRead_onto_for_degree A d m j),
    exact_loss]
  rfl

/-- At every stable gap the actual return attains the kernel factor
that divides the kernel count of every geometric backward map. -/
theorem backward_minimum_kernel_factor (sc : scalarEndomorphisms A) :
    ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ,
      Nat.card (backRead A d m j).ker = p^(carrierRank A d*j) ∧
      ∀ f : (Y) (m+j) ⟶ (Y) m, ∀ [IsMonHom f],
        p^(carrierRank A d*j) ∣ Nat.card (quotientReading A d f).ker := by
  obtain ⟨_,_,_,M,growth⟩ := carrierRank_spec A d
  refine ⟨M,fun m hm j => ⟨?_,?_⟩⟩
  · rw [exact_loss,show Nat.card (lost A d m j) = lossCount A d m j from rfl,growth m hm j]
  · intro f _
    obtain ⟨_,g,hg,_,e⟩ := backward_kernel_count_factor A d sc m j f
    let := hg
    rw [e,growth m hm j]
    exact dvd_mul_right _ _

set_option maxHeartbeats 370000 in
set_option backward.isDefEq.respectTransparency true in
/-- The forward cost is the complementary exponent to the minimum
backward cost, measured in the actual stable carrier rank. -/
theorem forward_kernel_count_carrierRank :
    ∃ M : ℕ, ∀ m ≥ M, ∀ j : ℕ,
      Nat.card (quotientReading A d (matchedForward A d m j)).ker =
        p^((16-carrierRank A d)*j) := by
  obtain ⟨U,r,_,forward⟩ := matchedForward_branch_count A d
  obtain ⟨V,s,_,_,split⟩ := torsion_pow_direct_sum A d
  obtain ⟨_,_,_,W,growth⟩ := carrierRank_spec A d
  let n := max U (max (V+1) W)
  have hU : U ≤ n := le_max_left _ _
  have hV : V+1 ≤ n := (le_max_left _ _).trans (le_max_right _ _)
  have hW : W ≤ n := (le_max_right _ _).trans (le_max_right _ _)
  have back := (split n hV 1).2.2.2.1
  rw [backStepKerK_eq_lost,show Nat.card (lost A d n 1) = lossCount A d n 1 from rfl,
    growth n hW 1,mul_one,mul_one] at back
  have s_eq : carrierRank A d = s :=
    Nat.pow_right_injective (Fact.out : p.Prime).two_le back
  have front := (split n hV 1).2.2.1
  change Nat.card (ptStepK A d (n+1) 1).ker = _ at front
  rw [← matchedForward_read] at front
  have e := (forward n hU 1).symm.trans front
  rw [mul_one,mul_one] at e
  have diff := Nat.pow_right_injective (Fact.out : p.Prime).two_le e
  refine ⟨n+1,fun m hm j => ?_⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  calc
    _ = p^((16-r)*j) := forward u (by omega) j
    _ = _ := congrArg (fun v : ℕ => p^(v*j)) (diff.trans (congrArg (16-·) s_eq.symm))

private theorem integer_approximation_for_return (m : ℕ) (B : Four O) :
    ∃ (E : Four ℤ) (L : Four O), E.map (Int.castRingHom O) = B + (p : O)^m • L := by
  have : NeZero (p^m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let red := PadicInt.toZModPow (p := p) m
  let E : Four ℤ := Matrix.of fun i j => ((red (B i j)).val : ℤ)
  have lift (i j : Index) : red (E i j : O) = red (B i j) := by
    change red (((red (B i j)).val : ℤ) : O) = red (B i j)
    rw [Int.cast_natCast, map_natCast, ZMod.natCast_zmod_val]
  have div (i j : Index) : (p : O)^m ∣ (E i j : O) - B i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
    exact lift i j
  choose entries he using div
  refine ⟨E,Matrix.of entries,?_⟩
  ext i j
  change (E i j : O) = B i j + (p : O)^m * entries i j
  exact sub_eq_iff_eq_add'.mp (he i j)

private theorem matrixPoints_add_large_multiple (m k : ℕ) (le : k ≤ m) (X Z : Four O) :
    matrixPoints A d.basis k (X + (p : O)^m • Z) = matrixPoints A d.basis k X := by
  change pointsHom A d.basis k (X + (p : O)^m • Z) = _
  rw [map_add]
  have vanishes : matrixPoints A d.basis k ((p : O)^m • Z) = 0 := by
    funext i
    change (Tate.synth d.basis ((p : O)^m • Z i)).val k = 0
    rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).mp
      ((addOrderOf_dvd_of_nsmul_eq_zero (Tate.torsion (Tate.synth d.basis (Z i)) k)).trans
        (pow_dvd_pow p le))
  change matrixPoints A d.basis k X + matrixPoints A d.basis k ((p : O)^m • Z) = _
  rw [vanishes,add_zero]

/-- Prescribe the raw coefficient before choosing the geometric return.
One descended map works at every tested precision of the same target. -/
theorem prescribed_raw_return (m j : ℕ) (B : Four O)
    (raw : B ∈ integralWords A d.basis H) :
    ∃ (f : (Y) (m+j) ⟶ (Y) m) (_ : IsMonHom f),
      ∀ k ≤ m, ∀ X : Four O,
        quotientReading A d f ((Q) (m+j) (matrixPoints A d.basis k X)) =
          p^j • (Q) m (matrixPoints A d.basis k (B * X)) := by
  obtain ⟨E,L,eq⟩ := integer_approximation_for_return m B
  have base : matrixPoints A d.basis m (E.map (Int.castRingHom O)) ∈ (K) m := by
    rw [eq,matrixPoints_add_large_multiple A d m m le_rfl]
    exact words_at A d.basis H m B raw
  obtain ⟨g,hg,desc⟩ := towerMatrixMap_descends A d E m (frame_integer_preserves A d E m base)
  let := hg
  refine ⟨backward A d m j ≫ g,inferInstance,fun k le X => ?_⟩
  rw [quotientReading_comp_for_trace]
  change quotientReading A d g (backRead A d m j ((Q) (m+j) (matrixPoints A d.basis k X))) = _
  rw [back_read, map_nsmul, map_nsmul, quotientReading_matrix_end A d m E g desc,
    integerTupleMap_matrixPoints, eq, add_mul, smul_mul_assoc,
    matrixPoints_add_large_multiple A d m k le]

/-- A common denominator for the saturated action algebra gives
prescribed geometric returns at all depths. It depends on the fixed
algebra and is independent of the gap and precision. -/
theorem prescribed_saturated_return :
    ∃ M : ℕ, ∀ (m j : ℕ) (B : Four O), B ∈ inside D →
      ∃ (f : (Y) (m+j) ⟶ (Y) m) (_ : IsMonHom f),
        ∀ k ≤ m, ∀ X : Four O,
          quotientReading A d f ((Q) (m+j) (matrixPoints A d.basis k X)) =
            p^(j+M) • (Q) m (matrixPoints A d.basis k (B * X)) := by
  classical
  let S := (inside D).toSubmodule
  let I := integralWords A d.basis H
  let b := Module.finBasis O S
  have clear (i : Fin (Module.finrank O S)) :
      ∃ n : ℕ, (p : O)^n • (b i : Four O) ∈ I := by
    obtain ⟨n,T,hT,e⟩ := clear_span A d.basis H (integralCast p (b i)) (by
      rw [← action_span]
      exact (b i).property)
    have eq : T = (p : O)^n • (b i : Four O) := by
      have h : integralCast p T = integralCast p ((p : O)^n • (b i : Four O)) := by
        rw [e,map_smul,← IsScalarTower.algebraMap_smul ℚ_[p] ((p : O)^n),map_pow,map_natCast]
      ext j k
      exact FaithfulSMul.algebraMap_injective O ℚ_[p] (congrFun (congrFun h j) k)
    exact ⟨n,eq ▸ hT⟩
  choose n hn using clear
  let M := Finset.univ.sup n
  have all : ∀ B ∈ S, (p : O)^M • B ∈ I := by
    let U := I.comap (((p : O)^M) • LinearMap.id)
    have le : (⊤ : Submodule O S) ≤ U.comap S.subtype := by
      rw [← b.span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change (p : O)^M • (b i : Four O) ∈ I
      have h : n i ≤ M := Finset.le_sup (Finset.mem_univ i)
      have eq : M = (M-n i)+n i := by omega
      rw [eq,pow_add,mul_smul]
      exact I.smul_mem _ (hn i)
    intro B hB
    exact le (show (⟨B,hB⟩ : S) ∈ (⊤ : Submodule O S) by trivial)
  refine ⟨M,fun m j B hB => ?_⟩
  obtain ⟨f,hf,read⟩ := prescribed_raw_return A d m j _ (all B hB)
  refine ⟨f,hf,fun k le X => ?_⟩
  rw [read k le X, smul_mul_assoc]
  have e : matrixPoints A d.basis k ((p : O)^M • (B*X)) =
      p^M • matrixPoints A d.basis k (B*X) := by
    funext i
    change (Tate.synth d.basis ((p : O)^M • (B*X) i)).val k =
      p^M • (Tate.synth d.basis ((B*X) i)).val k
    rw [map_smul,← Nat.cast_pow,Tate.eval_nat]
  rw [e,map_nsmul,← mul_smul,← pow_add]

/-- Two independently prescribed saturated actions are realized on
consecutive geometric legs with the same denominator bound. The
composite reads the ordered product of the chosen coefficients. -/
theorem prescribed_saturated_composition :
    ∃ M : ℕ, ∀ (m a b : ℕ) (B C : Four O), B ∈ inside D → C ∈ inside D →
      ∃ (f : (Y) (m+a) ⟶ (Y) m) (g : (Y) (m+a+b) ⟶ (Y) (m+a))
        (_ : IsMonHom f) (_ : IsMonHom g),
        (∀ k ≤ m, ∀ X : Four O, quotientReading A d f ((Q) (m+a) (matrixPoints A d.basis k X)) =
          p^(a+M) • (Q) m (matrixPoints A d.basis k (B * X))) ∧
        (∀ k ≤ m+a, ∀ X : Four O,
          quotientReading A d g ((Q) (m+a+b) (matrixPoints A d.basis k X)) =
            p^(b+M) • (Q) (m+a) (matrixPoints A d.basis k (C * X))) ∧
        ∀ k ≤ m, ∀ X : Four O, quotientReading A d (g ≫ f)
            ((Q) (m+a+b) (matrixPoints A d.basis k X)) =
          p^(a+b+2*M) • (Q) m (matrixPoints A d.basis k (B*C*X)) := by
  obtain ⟨M,chooseReturn⟩ := prescribed_saturated_return A d
  refine ⟨M,fun m a b B C hB hC => ?_⟩
  obtain ⟨f,hf,rf⟩ := chooseReturn m a B hB
  obtain ⟨g,hg,rg⟩ := chooseReturn (m+a) b C hC
  refine ⟨f,g,hf,hg,rf,rg,fun k le X => ?_⟩
  rw [quotientReading_comp_for_trace,rg k (le.trans (Nat.le_add_right m a)) X,
    map_nsmul,rf k le,← mul_smul,← pow_add,mul_assoc B C]
  congr 2
  omega

/-- Scalarity gives one integral matrix for the endomorphism at the
upper target. The same matrix descends at the lower target, and the
two descended maps commute with both geometric legs of the cut. -/
theorem scalar_endomorphism_cross_precision (sc : scalarEndomorphisms A) (m j : ℕ)
    (f : (Y) (m+j) ⟶ (Y) (m+j)) [IsMonHom f] :
    ∃ (E : Four ℤ) (g : (Y) m ⟶ (Y) m) (_ : IsMonHom g),
      (q) (m+j) ≫ f = towerMatrixMap A E ≫ (q) (m+j) ∧
      (q) m ≫ g = towerMatrixMap A E ≫ (q) m ∧
      g ≫ matchedForward A d m j = matchedForward A d m j ≫ f ∧
      f ≫ backward A d m j = backward A d m j ≫ g := by
  obtain ⟨E,g',_,comm',factor⟩ := backward_return_factors_at_target A d sc (m+j) 0 f
  have top : (q) (m+j) ≫ f = towerMatrixMap A E ≫ (q) (m+j) := by
    have bt : (q) (m+j) ≫ backward A d (m+j) 0 = (q) (m+j) := by
      have e := backward_eval A d (m+j) 0
      rw [pow_zero,pow_one] at e
      exact e
    rw [factor,← Category.assoc,bt,comm']
  have down (x : Quad A) (hx : x ∈ (K) m) : integerTupleMap A E x ∈ (K) m := by
    obtain ⟨y,hy,rfl⟩ := (depth_drop A d m j x).mp hx
    have e := quotientReading_matrix_end A d (m+j) E f top y
    rw [(project_zero A d.basis H _ _).mpr hy,map_zero] at e
    have mem := (project_zero A d.basis H _ _).mp e.symm
    rw [map_nsmul]
    exact (depth_drop A d m j _).mpr ⟨_,mem,rfl⟩
  obtain ⟨g,hg,bot⟩ := towerMatrixMap_descends A d E m down
  let := hg
  have : EffectiveEpi ((q) m).left := quotient_effective A d H m
  have : Epi ((q) m) := Over.epi_of_epi_left _
  have : EffectiveEpi ((q) (m+j)).left := quotient_effective A d H (m+j)
  have : Epi ((q) (m+j)) := Over.epi_of_epi_left _
  refine ⟨E,g,hg,top,bot,?_,?_⟩
  · apply (cancel_epi ((q) m)).mp
    rw [← Category.assoc,bot,Category.assoc,matchedForward_factor,
      ← Category.assoc ((q) m),matchedForward_factor,top]
  · apply (cancel_epi ((q) (m+j))).mp
    rw [← Category.assoc,top,Category.assoc,backward_eval,
      ← Category.assoc ((q) (m+j)),backward_eval,MonObj.pow_comp,bot,MonObj.comp_pow]

/-- The integral matrix of a descended target endomorphism has exactly
the raw-order congruence at that target. The converse constructs the
endomorphism by effective descent. -/
theorem towerMatrixMap_endomorphism_iff_raw (m : ℕ) (E : Four ℤ) :
    (∃ (g : (Y) m ⟶ (Y) m) (_ : IsMonHom g),
      (q) m ≫ g = towerMatrixMap A E ≫ (q) m) ↔
    ∃ B C : Four O, B ∈ integralWords A d.basis H ∧
      E.map (Int.castRingHom O) = B + (p : O)^m • C := by
  constructor
  · rintro ⟨g,hg,desc⟩
    let := hg
    let x := matrixPoints A d.basis m (1 : Four O)
    have mem : x ∈ (K) m := by
      change matrixPoints A d.basis m (1 : Four O) ∈ (K) m
      rw [frame_tuple_matrix A d m]
      exact orbit_base A d.basis H m
    have e := quotientReading_matrix_end A d m E g desc x
    rw [(project_zero A d.basis H _ _).mpr mem,map_zero] at e
    have hit := (project_zero A d.basis H _ _).mp e.symm
    rw [show x = matrixPoints A d.basis m (1 : Four O) from rfl,
      integerTupleMap_matrixPoints,mul_one,kernel_eq_integral_words A d m] at hit
    obtain ⟨B,hB,h⟩ := hit
    obtain ⟨C,he⟩ := matrix_congruence A d.basis h.symm
    exact ⟨B,C,hB,he⟩
  · rintro ⟨B,C,hB,e⟩
    have hit : matrixPoints A d.basis m (E.map (Int.castRingHom O)) ∈ (K) m := by
      rw [e,matrixPoints_add_large_multiple A d m m le_rfl]
      exact words_at A d.basis H m B hB
    obtain ⟨g,hg,h⟩ := towerMatrixMap_descends A d E m (frame_integer_preserves A d E m hit)
    exact ⟨g,hg,h⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
