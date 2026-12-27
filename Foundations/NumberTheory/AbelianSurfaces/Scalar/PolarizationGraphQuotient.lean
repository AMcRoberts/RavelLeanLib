/- Ravel Project, various models
The quotient morphism with kernel the polarization graph. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrincipalProductRetracts

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory Betti
open scoped MonoidalCategory CategoryTheory.MonObj Matrix

noncomputable section

section Coordinates
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- Four copies, bracketed in pairs. -/
abbrev fourCopies (X : C) := (X ⊗ X) ⊗ (X ⊗ X)

/-- The four coordinate projections in the order used in the quaternion matrix. -/
def fourCopyProj (X : C) : Fin 4 → (fourCopies X ⟶ X) :=
  ![fst _ _ ≫ fst _ _, fst _ _ ≫ snd _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _]

private def fourCopyLift {T X : C} (f : Fin 4 → (T ⟶ X)) : T ⟶ fourCopies X :=
  lift (lift (f 0) (f 1)) (lift (f 2) (f 3))

omit [BraidedCategory C] in
@[reassoc]
private theorem fourCopyLift_proj {T X : C} (f : Fin 4 → (T ⟶ X)) (i : Fin 4) :
    fourCopyLift f ≫ fourCopyProj X i = f i := by
  fin_cases i <;> simp [fourCopyLift, fourCopyProj, ← Category.assoc]

/-- The fourth Cartesian power of a morphism. -/
abbrev fourCopyMap {X Y : C} (f : X ⟶ Y) : fourCopies X ⟶ fourCopies Y :=
  (f ⊗ₘ f) ⊗ₘ (f ⊗ₘ f)

omit [BraidedCategory C] in
theorem fourCopyMap_proj {X Y : C} (f : X ⟶ Y) (i : Fin 4) :
    fourCopyMap f ≫ fourCopyProj Y i = fourCopyProj X i ≫ f := by
  fin_cases i <;> simp only [fourCopyProj, Matrix.cons_val_zero', Matrix.cons_val_succ',
    Category.assoc, tensorHom_fst_assoc, tensorHom_snd_assoc, tensorHom_fst, tensorHom_snd]

private theorem mul_isMonHom {T X : C} [MonObj T] [MonObj X] [IsCommMonObj X]
    (f g : T ⟶ X) [IsMonHom f] [IsMonHom g] : IsMonHom (f * g) := by
  change IsMonHom (lift f g ≫ μ[X])
  infer_instance

private theorem zpow_isMonHom {T X : C} [MonObj T] [GrpObj X] [IsCommMonObj X]
    (f : T ⟶ X) [IsMonHom f] (a : ℤ) : IsMonHom (f ^ a) := by
  have nat (n : ℕ) : IsMonHom (f ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      change IsMonHom (toUnit T ≫ η[X])
      infer_instance
    | succ n ih =>
      rw [pow_succ]
      exact mul_isMonHom _ _
  cases a with
  | ofNat n => simpa using nat n
  | negSucc n =>
    rw [zpow_negSucc]
    have := nat (n+1)
    infer_instance

/-- Apply the signed integral matrix by the actual group law on the fourfold product. -/
def fourCopyMatrix (X : C) [GrpObj X] [IsCommMonObj X]
    (Q : Matrix (Fin 4) (Fin 4) ℤ) : fourCopies X ⟶ fourCopies X :=
  fourCopyLift fun i =>
    (fourCopyProj X 0 ^ Q i 0) * (fourCopyProj X 1 ^ Q i 1) *
      (fourCopyProj X 2 ^ Q i 2) * (fourCopyProj X 3 ^ Q i 3)

instance {X : C} [MonObj X] (i : Fin 4) : IsMonHom (fourCopyProj X i) := by
  fin_cases i <;> simp only [fourCopyProj, Matrix.cons_val_zero', Matrix.cons_val_succ'] <;> infer_instance

instance {X : C} [GrpObj X] [IsCommMonObj X] (Q : Matrix (Fin 4) (Fin 4) ℤ) :
    IsMonHom (fourCopyMatrix X Q) := by
  let row (i : Fin 4) :=
    (fourCopyProj X 0 ^ Q i 0) * (fourCopyProj X 1 ^ Q i 1) *
      (fourCopyProj X 2 ^ Q i 2) * (fourCopyProj X 3 ^ Q i 3)
  have (i j : Fin 4) : IsMonHom (fourCopyProj X j ^ Q i j) := zpow_isMonHom _ _
  have (i : Fin 4) : IsMonHom ((fourCopyProj X 0 ^ Q i 0) * (fourCopyProj X 1 ^ Q i 1)) :=
    mul_isMonHom _ _
  have (i : Fin 4) : IsMonHom ((fourCopyProj X 0 ^ Q i 0) * (fourCopyProj X 1 ^ Q i 1) *
      (fourCopyProj X 2 ^ Q i 2)) := mul_isMonHom _ _
  have (i : Fin 4) : IsMonHom (row i) := mul_isMonHom _ _
  change IsMonHom (fourCopyLift row)
  unfold fourCopyLift
  infer_instance

theorem fourCopyMatrix_proj {T X : C} [GrpObj X] [IsCommMonObj X]
    (Q : Matrix (Fin 4) (Fin 4) ℤ) (x : T ⟶ fourCopies X) (i : Fin 4) :
    x ≫ fourCopyMatrix X Q ≫ fourCopyProj X i =
      (x ≫ fourCopyProj X 0) ^ Q i 0 * (x ≫ fourCopyProj X 1) ^ Q i 1 *
        (x ≫ fourCopyProj X 2) ^ Q i 2 * (x ≫ fourCopyProj X 3) ^ Q i 3 := by
  rw [fourCopyMatrix, fourCopyLift_proj]
  simp only [MonObj.comp_mul, GrpObj.comp_zpow]

variable {X Y : C} [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]

/-- The change of coordinates `(x,y) ↦ (x,y-Qx)` and its inverse. -/
def graphShear (q : X ⟶ X) : X ⊗ X ≅ X ⊗ X where
  hom := lift (fst X X) (snd X X * (fst X X ≫ q)⁻¹)
  inv := lift (fst X X) (snd X X * (fst X X ≫ q))
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [MonObj.comp_mul, ← Category.assoc]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [MonObj.comp_mul, GrpObj.comp_inv, lift_fst_assoc, mul_assoc]

instance (q : X ⟶ X) [IsMonHom q] : IsMonHom (graphShear q).hom := by
  change IsMonHom (lift (fst X X) (snd X X * (fst X X ≫ q)⁻¹))
  have : IsMonHom (snd X X * (fst X X ≫ q)⁻¹) := mul_isMonHom _ _
  infer_instance

/-- The graph quotient map on products, with target coordinates in the order
`(λ x, y-Qx)`. -/
def polarizationGraphMap (pol : X ⟶ Y) (q : X ⟶ X) : X ⊗ X ⟶ Y ⊗ X :=
  (graphShear q).hom ≫ (pol ⊗ₘ 𝟙 X)

instance (pol : X ⟶ Y) (q : X ⟶ X) [IsMonHom pol] [IsMonHom q] :
    IsMonHom (polarizationGraphMap pol q) := by
  unfold polarizationGraphMap
  infer_instance

/-- Equality in the quotient is exactly a change by an element of the graph.
The test object is arbitrary, so the identity applies on the scheme kernel pair. -/
theorem polarizationGraphMap_fiber {T : C} (pol : X ⟶ Y) (q : X ⟶ X)
    [IsMonHom pol] [IsMonHom q] (u v : T ⟶ X ⊗ X) :
    u ≫ polarizationGraphMap pol q = v ≫ polarizationGraphMap pol q ↔
      ((u ≫ fst X X) * (v ≫ fst X X)⁻¹) ≫ pol = 1 ∧
      (u ≫ snd X X) * (v ≫ snd X X)⁻¹ =
        ((u ≫ fst X X) * (v ≫ fst X X)⁻¹) ≫ q := by
  have first (a : T ⟶ X ⊗ X) :
      a ≫ polarizationGraphMap pol q ≫ fst Y X = (a ≫ fst X X) ≫ pol := by
    simp [polarizationGraphMap, graphShear]
  have second (a : T ⟶ X ⊗ X) :
      a ≫ polarizationGraphMap pol q ≫ snd Y X =
        (a ≫ snd X X) * ((a ≫ fst X X) ≫ q)⁻¹ := by
    simp [polarizationGraphMap, graphShear, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
  simp only [MonObj.mul_comp, GrpObj.inv_comp]
  constructor
  · intro e
    refine ⟨mul_inv_eq_one.mpr ?_, ?_⟩
    · simpa only [Category.assoc, first] using congrArg (fun f => f ≫ fst Y X) e
    · have s := congrArg (fun f => f ≫ snd Y X) e
      simp only [Category.assoc] at s
      rw [second, second] at s
      exact (div_eq_div_iff_div_eq_div.mp (by simpa only [div_eq_mul_inv] using s) : _)
  · rintro ⟨h₁, h₂⟩
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, first] using mul_inv_eq_one.mp h₁
    · simp only [Category.assoc, second]
      exact (by simpa only [div_eq_mul_inv] using
        (div_eq_div_iff_div_eq_div.mpr (by simpa only [div_eq_mul_inv, Category.assoc] using h₂) : _))


omit [BraidedCategory C] in
private theorem fourCopy_hom_ext {T A : C} {f g : T ⟶ fourCopies A}
    (h : ∀ i, f ≫ fourCopyProj A i = g ≫ fourCopyProj A i) : f = g := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).trans ((h 0).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((h 1).trans (Category.assoc _ _ _).symm)
  · apply CartesianMonoidalCategory.hom_ext
    · exact (Category.assoc _ _ _).trans ((h 2).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).trans ((h 3).trans (Category.assoc _ _ _).symm)

/-- The grouped target of the graph quotient is the four-pair product used
in the retraction, with the model first in each displayed pair. -/
def groupedFourPairIso (X Y : C) : fourCopies Y ⊗ fourCopies X ≅ fourPairProduct X Y where
  hom := fourCopyLift fun i =>
    lift (snd _ _ ≫ fourCopyProj X i) (fst _ _ ≫ fourCopyProj Y i)
  inv := lift (fourCopyLift fun i => fourCopyProj (X ⊗ Y) i ≫ snd X Y)
    (fourCopyLift fun i => fourCopyProj (X ⊗ Y) i ≫ fst X Y)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply fourCopy_hom_ext
      intro i
      simp only [Category.assoc, lift_fst_assoc, fourCopyLift_proj, Category.id_comp]
      rw [fourCopyLift_proj_assoc, CartesianMonoidalCategory.lift_snd]
    · apply fourCopy_hom_ext
      intro i
      simp only [Category.assoc, lift_snd_assoc, fourCopyLift_proj, Category.id_comp]
      rw [fourCopyLift_proj_assoc, CartesianMonoidalCategory.lift_fst]
  inv_hom_id := by
    apply fourCopy_hom_ext
    intro i
    simp only [Category.assoc, fourCopyLift_proj, Category.id_comp]
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst, lift_snd_assoc, fourCopyLift_proj]
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_snd, lift_fst_assoc, fourCopyLift_proj]

instance (X Y : C) [MonObj X] [MonObj Y] : IsMonHom (groupedFourPairIso X Y).hom := by
  let f (i : Fin 4) := lift (snd (fourCopies Y) (fourCopies X) ≫ fourCopyProj X i)
    (fst (fourCopies Y) (fourCopies X) ≫ fourCopyProj Y i)
  have (i : Fin 4) : IsMonHom (f i) := by dsimp [f]; infer_instance
  change IsMonHom (fourCopyLift f)
  unfold fourCopyLift
  infer_instance

end Coordinates

section ArithmeticGraph

variable {L : IntermediateField ℚ Closure}
variable {X Y Z W : FieldVariety L}

private theorem fieldTensor_cover (f : X ⟶ Y) (g : Z ⟶ W)
    [Flat f.left] [Flat g.left] [IsFinite f.left] [IsFinite g.left]
    [Surjective f.left] [Surjective g.left] :
    Flat (f ⊗ₘ g).left ∧ IsFinite (f ⊗ₘ g).left ∧ Surjective (f ⊗ₘ g).left := by
  have : MorphismProperty.IsStableUnderComposition (@Surjective.{0}) :=
    ⟨fun _ _ hf hg => ⟨hg.1.comp hf.1⟩⟩
  rw [Over.tensorHom_left]
  exact ⟨MorphismProperty.pullbackMap (P := @Flat) ‹_› ‹_› f.w.symm g.w.symm,
    MorphismProperty.pullbackMap (P := @IsFinite) ‹_› ‹_› f.w.symm g.w.symm,
    MorphismProperty.pullbackMap (P := @Surjective.{0}) ‹_› ‹_› f.w.symm g.w.symm⟩

variable [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]

omit [GrpObj Y] [IsCommMonObj Y] in
/-- The finite faithfully flat cover of the product is the actual graph morphism.
It is the product isogeny after the group automorphism that subtracts the graph. -/
theorem fourCopy_graph_cover (pol : X ⟶ Y) (Q : Matrix (Fin 4) (Fin 4) ℤ)
    [Flat pol.left] [IsFinite pol.left] [Surjective pol.left] :
    let q := polarizationGraphMap (fourCopyMap pol) (fourCopyMatrix X Q)
    Flat q.left ∧ IsFinite q.left ∧ Surjective q.left := by
  let f := pol ⊗ₘ pol
  have ⟨ff, fi, fs⟩ := fieldTensor_cover pol pol
  let g := fourCopyMap pol
  have ⟨gf, gi, gs⟩ := fieldTensor_cover f f
  let j := g ⊗ₘ (𝟙 (fourCopies X))
  have : IsIso (Over.Hom.left (𝟙 (fourCopies X))) := by rw [Over.id_left]; infer_instance
  have ⟨jf, ji, js⟩ := fieldTensor_cover g (𝟙 (fourCopies X))
  let e := graphShear (fourCopyMatrix X Q)
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  change Flat (e.hom.left ≫ j.left) ∧ IsFinite (e.hom.left ≫ j.left) ∧
    Surjective (e.hom.left ≫ j.left)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- An invariant morphism on the eightfold product descends uniquely to the
target of the product isogeny. Invariance is tested on graph differences over
every test scheme, which includes the two projections of the kernel pair. -/
theorem fourCopy_graph_descend (pol : X ⟶ Y) (Q : Matrix (Fin 4) (Fin 4) ℤ)
    [IsMonHom pol] [Flat pol.left] [IsFinite pol.left] [Surjective pol.left]
    (a : fourCopies X ⊗ fourCopies X ⟶ Z)
    (invariant : ∀ {T : FieldVariety L} (u v : T ⟶ fourCopies X ⊗ fourCopies X),
      let s := (u ≫ fst _ _) * (v ≫ fst _ _)⁻¹
      s ≫ fourCopyMap pol = 1 →
      (u ≫ snd _ _) * (v ≫ snd _ _)⁻¹ = s ≫ fourCopyMatrix X Q →
      u ≫ a = v ≫ a) :
    ∃! b : fourCopies Y ⊗ fourCopies X ⟶ Z,
      polarizationGraphMap (fourCopyMap pol) (fourCopyMatrix X Q) ≫ b = a := by
  let q := polarizationGraphMap (fourCopyMap pol) (fourCopyMatrix X Q)
  have ⟨flat, finite, surj⟩ := fourCopy_graph_cover pol Q
  have : EffectiveEpi q.left := inferInstance
  have rel {T : Scheme} (u v : T ⟶ (fourCopies X ⊗ fourCopies X).left)
      (h : u ≫ q.left = v ≫ q.left) : u ≫ a.left = v ≫ a.left := by
    let S : FieldVariety L := Over.mk (u ≫ (fourCopies X ⊗ fourCopies X).hom)
    let u' : S ⟶ fourCopies X ⊗ fourCopies X := Over.homMk u rfl
    let v' : S ⟶ fourCopies X ⊗ fourCopies X := Over.homMk v (by
      change v ≫ (fourCopies X ⊗ fourCopies X).hom = u ≫ (fourCopies X ⊗ fourCopies X).hom
      rw [← q.w, ← Category.assoc, ← Category.assoc, h])
    have eq : u' ≫ q = v' ≫ q := Over.OverMorphism.ext h
    obtain ⟨h₁,h₂⟩ := (polarizationGraphMap_fiber (fourCopyMap pol) (fourCopyMatrix X Q) u' v').mp eq
    exact congrArg (fun f => f.left) (invariant u' v' h₁ h₂)
  let b := EffectiveEpi.desc q.left a.left rel
  have hb : q.left ≫ b = a.left := EffectiveEpi.fac _ _ _
  have base : b ≫ Z.hom = (fourCopies Y ⊗ fourCopies X).hom := by
    rw [← cancel_epi q.left, ← Category.assoc, hb, Over.w, Over.w]
  refine ⟨Over.homMk b base, Over.OverMorphism.ext hb, ?_⟩
  intro c hc
  apply Over.OverMorphism.ext
  apply (cancel_epi q.left).mp
  exact (congrArg (fun f => f.left) hc).trans hb.symm


end ArithmeticGraph

section PrincipalModelGraph

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (n : ℕ)
variable {Y : FieldVariety (principalField A d.basis)} [GrpObj Y] [IsCommMonObj Y]

/-- The quotient morphism for a polarization isogeny of a principal model.
The source is eight copies of that model and the coordinate order on the
target is four copies of the codomain followed by four of the model. -/
def principalModel_graphQuotient (pol : principalModel A d n ⟶ Y)
    (Q : Matrix (Fin 4) (Fin 4) ℤ) :=
  polarizationGraphMap (fourCopyMap pol) (fourCopyMatrix (principalModel A d n) Q)

/-- The quotient morphism built with the integral four-square matrix is an
effective epimorphism, with the graph fibre relation on every arithmetic test. -/
theorem principalModel_effective_graphQuotient (pol : principalModel A d n ⟶ Y)
    [IsMonHom pol] [Flat pol.left] [IsFinite pol.left] [Surjective pol.left]
    (N : ℕ) (hN : 0 < N) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ,
      (Q.map (Int.castRingHom (ZMod N)))ᵀ * Q.map (Int.castRingHom (ZMod N)) = -1 ∧
      EffectiveEpi (principalModel_graphQuotient A d n pol Q).left ∧
      ∀ {T : FieldVariety (principalField A d.basis)}
        (u v : T ⟶ fourCopies (principalModel A d n) ⊗ fourCopies (principalModel A d n)),
        u ≫ principalModel_graphQuotient A d n pol Q = v ≫ principalModel_graphQuotient A d n pol Q ↔
          ((u ≫ fst _ _) * (v ≫ fst _ _)⁻¹) ≫ fourCopyMap pol = 1 ∧
          (u ≫ snd _ _) * (v ≫ snd _ _)⁻¹ =
            ((u ≫ fst _ _) * (v ≫ fst _ _)⁻¹) ≫ fourCopyMatrix (principalModel A d n) Q := by
  obtain ⟨Q, _, h⟩ := exists_fourPair_kernel_matrix N hN
  obtain ⟨flat, finite, surj⟩ := fourCopy_graph_cover pol Q
  refine ⟨Q, h, ?_, ?_⟩
  · change EffectiveEpi (polarizationGraphMap (fourCopyMap pol) (fourCopyMatrix _ Q)).left
    infer_instance
  · intro T u v
    exact polarizationGraphMap_fiber (fourCopyMap pol) (fourCopyMatrix _ Q) u v

/-- The graph quotient with the target in the same coordinate order as
`principalModel_fourPair_retract`. -/
def principalModel_pairedGraphQuotient (pol : principalModel A d n ⟶ Y)
    (Q : Matrix (Fin 4) (Fin 4) ℤ) :
    fourCopies (principalModel A d n) ⊗ fourCopies (principalModel A d n) ⟶
      fourPairProduct (principalModel A d n) Y :=
  principalModel_graphQuotient A d n pol Q ≫ (groupedFourPairIso (principalModel A d n) Y).hom

instance (pol : principalModel A d n ⟶ Y) (Q : Matrix (Fin 4) (Fin 4) ℤ) [IsMonHom pol] :
    IsMonHom (principalModel_pairedGraphQuotient A d n pol Q) := by
  unfold principalModel_pairedGraphQuotient principalModel_graphQuotient
  infer_instance

omit [GrpObj Y] [IsCommMonObj Y] in
/-- The graph cover of the retract target is finite faithfully flat in the
paired coordinate order as well. -/
theorem principalModel_pairedGraphQuotient_cover (pol : principalModel A d n ⟶ Y)
    (Q : Matrix (Fin 4) (Fin 4) ℤ) [Flat pol.left] [IsFinite pol.left] [Surjective pol.left] :
    let q := principalModel_pairedGraphQuotient A d n pol Q
    Flat q.left ∧ IsFinite q.left ∧ Surjective q.left := by
  obtain ⟨flat, finite, surj⟩ := fourCopy_graph_cover pol Q
  let e := groupedFourPairIso (principalModel A d n) Y
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  change Flat ((principalModel_graphQuotient A d n pol Q).left ≫ e.hom.left) ∧
    IsFinite ((principalModel_graphQuotient A d n pol Q).left ≫ e.hom.left) ∧
    Surjective ((principalModel_graphQuotient A d n pol Q).left ≫ e.hom.left)
  delta principalModel_graphQuotient
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end PrincipalModelGraph

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
