/- Ravel Project, various models
The fourfold product retraction and the quaternion action on the polarization kernel. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.IntegralDirectFactorFiniteness
import Mathlib.NumberTheory.SumFourSquares

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open CategoryTheory CartesianMonoidalCategory
open scoped MonoidalCategory Matrix CategoryTheory.MonObj

noncomputable section

/-- The actual fourfold product of a model and its prospective dual. -/
abbrev fourPairProduct {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y : C) :=
  (((X ⊗ Y) ⊗ (X ⊗ Y)) ⊗ ((X ⊗ Y) ⊗ (X ⊗ Y)))

section Retraction
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (X Y : C) [BraidedCategory C] [MonObj X] [MonObj Y]

/-- Insert the model in each first coordinate, with the identity in the dual coordinates. -/
def fourPairInclusion : X ⟶ fourPairProduct X Y :=
  let a := lift (𝟙 X) ((toUnit X) ≫ η[Y])
  lift (lift a a) (lift a a)

/-- Read the model coordinate from the first factor of the fourfold product. -/
def fourPairProjection : fourPairProduct X Y ⟶ X :=
  fst _ _ ≫ fst _ _ ≫ fst _ _

instance : IsMonHom (fourPairInclusion X Y) := by
  unfold fourPairInclusion
  infer_instance

instance : IsMonHom (fourPairProjection X Y) := by
  unfold fourPairProjection
  infer_instance

omit [BraidedCategory C] [MonObj X] in
theorem fourPair_retraction : fourPairInclusion X Y ≫ fourPairProjection X Y = 𝟙 X := by
  simp [fourPairInclusion, fourPairProjection, ← Category.assoc]

end Retraction

private def quaternionBlock {R : Type*} [Ring R] (a b c d : R) : Matrix (Fin 4) (Fin 4) R :=
  !![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a]

private theorem quaternionBlock_transpose_mul {R : Type*} [CommRing R] (a b c d : R) :
    (quaternionBlock a b c d)ᵀ * quaternionBlock a b c d =
      (a^2 + b^2 + c^2 + d^2) • (1 : Matrix (Fin 4) (Fin 4) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionBlock, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- The integral quaternion matrix needed for a polarization kernel killed by `N`.
Its transpose times itself reduces to negative identity on that kernel. -/
theorem exists_fourPair_kernel_matrix (N : ℕ) (hN : 0 < N) :
    ∃ Q : Matrix (Fin 4) (Fin 4) ℤ,
      Qᵀ * Q = ((N : ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
      (Q.map (Int.castRingHom (ZMod N)))ᵀ * Q.map (Int.castRingHom (ZMod N)) = -1 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (N - 1)
  have h' := congrArg (fun n : ℕ => (n : ℤ)) h
  change ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℕ) : ℤ) = ((N - 1 : ℕ) : ℤ) at h'
  push_cast [Nat.cast_sub (Nat.succ_le_of_lt hN)] at h'
  let Q := quaternionBlock (a : ℤ) b c d
  have prod : Qᵀ * Q = ((N : ℤ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    rw [quaternionBlock_transpose_mul, h']
  refine ⟨Q, prod, ?_⟩
  have e := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => M.map (Int.castRingHom (ZMod N))) prod
  rw [Matrix.map_mul] at e
  change (Q.map (Int.castRingHom (ZMod N)))ᵀ * Q.map (Int.castRingHom (ZMod N)) = _ at e
  rw [e]
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_sub, map_natCast,
    ZMod.natCast_self, map_one, zero_sub, Matrix.neg_apply, neg_mul, one_mul]
  congr 1
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]


private def kernelMatrixAction {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (Q : Matrix (Fin 4) (Fin 4) R) (x : Fin 4 → G) (i : Fin 4) : G :=
  ∑ j, Q i j • x j

/-- The four-square matrix acts anti-isometrically on the product pairing of
any kernel with its natural module structure over the annihilating residue ring. -/
theorem exists_fourPair_kernel_antiisometry (N : ℕ) (hN : 0 < N)
    {G M : Type*} [AddCommGroup G] [Module (ZMod N) G]
    [AddCommGroup M] [Module (ZMod N) M]
    (pair : G →ₗ[ZMod N] G →ₗ[ZMod N] M) :
    ∃ f : (Fin 4 → G) →ₗ[ZMod N] (Fin 4 → G),
      (∀ x y : Fin 4 → G, (∑ i, pair (f x i) (f y i)) = -(∑ i, pair (x i) (y i))) ∧
        Function.Injective f ∧
        ∀ (g : G →ₗ[ZMod N] G) (x : Fin 4 → G) (i : Fin 4),
          f (fun j => g (x j)) i = g (f x i) := by
  obtain ⟨Q, _, hQ⟩ := exists_fourPair_kernel_matrix N hN
  let B := Q.map (Int.castRingHom (ZMod N))
  change Bᵀ * B = -1 at hQ
  let f : (Fin 4 → G) →ₗ[ZMod N] (Fin 4 → G) :=
    { toFun := kernelMatrixAction B
      map_add' x y := by funext i; simp [kernelMatrixAction, smul_add, Finset.sum_add_distrib]
      map_smul' a x := by
        funext i
        simp only [RingHom.id_apply, kernelMatrixAction, Pi.smul_apply, Finset.smul_sum, smul_smul]
        exact Finset.sum_congr rfl (fun j _ => by rw [mul_comm]) }
  have coeff (j k : Fin 4) : ∑ i, B i j * B i k = (-1 : Matrix (Fin 4) (Fin 4) (ZMod N)) j k :=
    congrArg (fun Z : Matrix (Fin 4) (Fin 4) (ZMod N) => Z j k) hQ
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y
    calc
      (∑ i, pair (f x i) (f y i)) =
          ∑ i, ∑ j, ∑ k, (B i j * B i k) • pair (x j) (y k) := by
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk, kernelMatrixAction, map_sum,
          LinearMap.sum_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_smul]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ j, ∑ k, (∑ i, B i j * B i k) • pair (x j) (y k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        simp only [Finset.sum_smul]
      _ = _ := by
        simp only [coeff, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [Matrix.one_apply_ne hk.symm]
        · simp
  · have left (x : Fin 4 → G) (j : Fin 4) : kernelMatrixAction Bᵀ (f x) j = -x j := by
      calc
        _ = ∑ i, ∑ k, (B i j * B i k) • x k := by
          simp only [kernelMatrixAction, Matrix.transpose_apply, f, LinearMap.coe_mk,
            AddHom.coe_mk, Finset.smul_sum, smul_smul]
        _ = ∑ k, (∑ i, B i j * B i k) • x k := by rw [Finset.sum_comm]; simp only [Finset.sum_smul]
        _ = _ := by
          simp only [coeff, Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk
            simp [Matrix.one_apply_ne hk.symm]
          · simp
    intro x y h
    funext j
    apply neg_injective
    rw [← left x, ← left y, h]
  · intro g x i
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, kernelMatrixAction, map_sum, LinearMap.map_smul]


/-- The graph of the quaternion action is its own orthogonal complement for
the doubled product pairing on the finite kernel. -/
theorem exists_fourPair_selfOrthogonal_graph (N : ℕ) (hN : 0 < N)
    {G M : Type*} [AddCommGroup G] [Module (ZMod N) G] [Finite G]
    [AddCommGroup M] [Module (ZMod N) M]
    (pair : G →ₗ[ZMod N] G →ₗ[ZMod N] M)
    (separates : ∀ z : G, (∀ x : G, pair x z = 0) → z = 0) :
    ∃ f : (Fin 4 → G) →ₗ[ZMod N] (Fin 4 → G),
      (∀ (g : G →ₗ[ZMod N] G) (x : Fin 4 → G) (i : Fin 4),
        f (fun j => g (x j)) i = g (f x i)) ∧
      ∀ z w : Fin 4 → G,
        (∀ x : Fin 4 → G, (∑ i, pair (x i) (z i)) + (∑ i, pair (f x i) (w i)) = 0)
          ↔ w = f z := by
  obtain ⟨f, flip, inj, natural⟩ := exists_fourPair_kernel_antiisometry N hN pair
  refine ⟨f, natural, fun z w => ?_⟩
  obtain ⟨v, rfl⟩ := (Finite.injective_iff_surjective.mp inj) w
  rw [inj.eq_iff, eq_comm (a := v)]
  refine ⟨?_, ?_⟩
  · intro orth
    funext j
    apply sub_eq_zero.mp
    apply separates
    intro x
    classical
    let a : Fin 4 → G := Pi.single j x
    have e := orth a
    rw [flip] at e
    have single (v : Fin 4 → G) : ∑ i, pair (a i) (v i) = pair x (v j) := by
      rw [Finset.sum_eq_single j]
      · simp [a]
      · intro i _ h
        simp [a, Pi.single_eq_of_ne h]
      · simp
    rwa [single, single, ← sub_eq_add_neg, ← map_sub] at e
  · rintro rfl x
    rw [flip, add_neg_cancel]

section PrincipalModel
open AlgebraicGeometry Betti
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p) (n : ℕ)
variable (Y : FieldVariety (principalField A d.basis)) [MonObj Y]

/-- Each arithmetic principal model is a monoid retract of its actual fourfold
product with a second arithmetic group scheme over the same field. -/
theorem principalModel_fourPair_retract :
    ∃ (inc : principalModel A d n ⟶ fourPairProduct (principalModel A d n) Y)
      (proj : fourPairProduct (principalModel A d n) Y ⟶ principalModel A d n),
      IsMonHom inc ∧ IsMonHom proj ∧ inc ≫ proj = 𝟙 _ :=
  ⟨fourPairInclusion _ _, fourPairProjection _ _, inferInstance, inferInstance, fourPair_retraction _ _⟩

private theorem fieldProduct_proper {L : IntermediateField ℚ Closure} (X Y : FieldVariety L)
    [IsProper X.hom] [IsProper Y.hom] : IsProper (X ⊗ Y).hom := by
  change IsProper (Limits.pullback.fst X.hom Y.hom ≫ X.hom)
  infer_instance

omit [MonObj Y] in
/-- The fourfold product target is proper over the same principal field. -/
theorem principalModel_fourPair_proper [IsProper Y.hom] :
    IsProper (fourPairProduct (principalModel A d n) Y).hom := by
  let X := principalModel A d n
  have hX : IsProper X.hom := field_proper A d _ n
  have hXY := @fieldProduct_proper _ X Y hX inferInstance
  have h₂ := @fieldProduct_proper _ (X ⊗ Y) (X ⊗ Y) hXY hXY
  exact @fieldProduct_proper _ ((X ⊗ Y) ⊗ (X ⊗ Y)) ((X ⊗ Y) ⊗ (X ⊗ Y)) h₂ h₂

end PrincipalModel

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
