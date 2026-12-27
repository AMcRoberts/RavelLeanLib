/- Ravel Project, various models
Matrix transport for the polarized Tate pairing and its contravariant dual. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PolarizedTranslation
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SurfaceInput
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem lift_primitiveRoot (n : ℕ) {w : Closure}
    (primitive : IsPrimitiveRoot w (p ^ (n + 1))) :
    ∃ z : Closure, IsPrimitiveRoot z (p ^ (n + 2)) ∧ z ^ p = w := by
  have prime : p.Prime := Fact.out
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w prime.pos
  refine ⟨z, ⟨?_, ?_⟩, hz⟩
  · rw [pow_succ' p (n + 1), pow_mul, hz, primitive.pow_eq_one]
  · intro l hl
    have hw : w ^ l = 1 := by rw [← hz, pow_right_comm, hl, one_pow]
    obtain ⟨k, rfl⟩ := primitive.dvd_of_pow_eq_one l hw
    have last : IsPrimitiveRoot (w ^ p ^ n) p :=
      primitive.pow (pow_pos prime.pos _) (pow_succ p n)
    have hk : (w ^ p ^ n) ^ k = 1 := by
      rwa [← hz, ← pow_mul, ← pow_mul, ← mul_assoc, ← pow_succ' p n]
    obtain ⟨j, rfl⟩ := last.dvd_of_pow_eq_one k hk
    exact ⟨j, by rw [pow_succ p (n + 1), mul_assoc]⟩

/-- Primitive roots in the positive levels of the cyclotomic tower, including at two. -/
theorem exists_compatible_primitiveRoots :
    ∃ ζ : ℕ → Closure, (∀ n, IsPrimitiveRoot (ζ n) (p ^ (n + 1))) ∧
      ∀ n, ζ (n + 1) ^ p = ζ n := by
  have prime : p.Prime := Fact.out
  let : NeZero (p : Closure) := ⟨by exact_mod_cast prime.ne_zero⟩
  let : HasEnoughRootsOfUnity Closure p := IsSepClosed.hasEnoughRootsOfUnity Closure p
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Closure p
  let next (n : ℕ) (a : {z : Closure // IsPrimitiveRoot z (p ^ (n + 1))}) :=
    lift_primitiveRoot n a.property
  let thread (n : ℕ) : {z : Closure // IsPrimitiveRoot z (p ^ (n + 1))} :=
    Nat.rec ⟨w, by change IsPrimitiveRoot w (p ^ 1); simpa only [pow_one] using hw⟩
      (fun n a => ⟨(next n a).choose, (next n a).choose_spec.1⟩) n
  exact ⟨fun n => (thread n).val, fun n => (thread n).property,
    fun n => (next n (thread n)).choose_spec.2⟩

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

/-- Use a unit pairing to normalize the second vector, then remove both
pairings with the resulting plane. This correction uses alternation at every prime. -/
theorem alternating_unitPivot {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (form : LinearMap.BilinForm R M) (alt : form.IsAlt) (x y : M) (u : Rˣ)
    (pivot : form x y = u) (z : M) :
    let y' := (-(↑u⁻¹ : R)) • y
    let z' := z + form z y' • x - form z x • y'
    form x y' = -1 ∧ form z' x = 0 ∧ form z' y' = 0 := by
  let y' := (-(↑u⁻¹ : R)) • y
  have xy : form x y' = -1 := by
    change form x ((-(↑u⁻¹ : R)) • y) = -1
    rw [map_smul, smul_eq_mul, pivot, neg_mul, Units.inv_mul]
  have yx : form y' x = 1 := by rw [← alt.neg_eq x y', xy, neg_neg]
  refine ⟨xy, ?_, ?_⟩
  · change form (z + form z y' • x - form z x • y') x = 0
    simp [smul_eq_mul, alt.self_eq_zero x, yx]
  · change form (z + form z y' • x - form z x • y') y' = 0
    simp [smul_eq_mul, alt.self_eq_zero y', xy]

section PairedPlane

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (form : LinearMap.BilinForm R M) {x y : M}

/-- Vectors orthogonal to both generators of a paired plane. -/
def pairedComplement (x y : M) : Submodule R M :=
  LinearMap.ker (form x) ⊓ LinearMap.ker (form y)

/-- Remove the two plane coordinates from a vector. -/
def pairedProjection (alt : form.IsAlt) (xy : form x y = -1) :
    M →ₗ[R] pairedComplement form x y :=
  let P : M →ₗ[R] M := LinearMap.id - (form y).smulRight x + (form x).smulRight y
  P.codRestrict _ (fun z => by
    have yx : form y x = 1 := by rw [← alt.neg_eq x y, xy, neg_neg]
    change form x (z - form y z • x + form x z • y) = 0 ∧
      form y (z - form y z • x + form x z • y) = 0
    constructor <;> simp [smul_eq_mul, alt.self_eq_zero, xy, yx])

private theorem pairedProjection_apply (alt : form.IsAlt) (xy : form x y = -1) (z : M) :
    (pairedProjection form alt xy z : M) = z - form y z • x + form x z • y := rfl

/-- Split a module into the paired plane and its orthogonal complement. -/
def pairedPlaneSplit (alt : form.IsAlt) (xy : form x y = -1) :
    M ≃ₗ[R] (R × R) × pairedComplement form x y := by
  have yx : form y x = 1 := by rw [← alt.neg_eq x y, xy, neg_neg]
  let P := pairedProjection form alt xy
  let coord := ((form y).prod (-(form x))).prod P
  refine
    { coord with
      invFun := fun v => v.1.1 • x + v.1.2 • y + v.2.val
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    change form y z • x + (-form x z) • y + (P z : M) = z
    rw [pairedProjection_apply, neg_smul]
    abel
  · rintro ⟨⟨s, t⟩, w⟩
    have wx : form x w.val = 0 := w.property.1
    have wy : form y w.val = 0 := w.property.2
    let z : M := s • x + t • y + w.val
    have hz₁ : form y z = s := by simp [z, smul_eq_mul, wy, yx, alt.self_eq_zero]
    have hz₂ : form x z = -t := by simp [z, smul_eq_mul, wx, xy, alt.self_eq_zero]
    change ((form y z, -form x z), P z) = ((s, t), w)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [hz₁, hz₂, neg_neg]
    · rw [pairedProjection_apply, hz₁, hz₂, neg_smul]
      dsimp only [z]
      abel

/-- A surjective pairing remains surjective on the complement of a paired plane. -/
theorem pairedComplement_perfect (alt : form.IsAlt) (xy : form x y = -1)
    (perfect : Function.Surjective form) :
    Function.Surjective (form.restrict (pairedComplement form x y)) := by
  let P := pairedProjection form alt xy
  intro φ
  obtain ⟨z, hz⟩ := perfect (φ.comp P)
  refine ⟨P z, ?_⟩
  ext w
  have xw : form x w.val = 0 := w.property.1
  have yw : form y w.val = 0 := w.property.2
  have unchanged : P w.val = w := Subtype.ext (by
    rw [pairedProjection_apply, xw, yw, zero_smul, zero_smul, sub_zero, add_zero])
  change form (P z : M) w.val = φ w
  calc
    _ = form z w.val := by rw [pairedProjection_apply]; simp [xw, yw]
    _ = φ (P w.val) := congrArg (fun l : M →ₗ[R] R => l w.val) hz
    _ = _ := congrArg φ unchanged

end PairedPlane

/-- Surjectivity of the pairing map supplies a unit pivot against a vector of
the existing Tate basis. -/
theorem FirstLevel.exists_unitPivot (d : FirstLevel A p)
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p)) (perfect : Function.Surjective form)
    (i : Index) : ∃ x, form x (d.basis i) = 1 := by
  obtain ⟨x, hx⟩ := perfect (d.basis.coord i)
  exact ⟨x, by rw [hx, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same]⟩

/-- A perfect alternating form on this rank-four lattice admits a basis whose
Gram matrix has the sign and index order used by `Deck.frobDeck`. -/
theorem FirstLevel.exists_pairedBasis (d : FirstLevel A p)
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p)) (alt : form.IsAlt)
    (perfect : Function.Surjective form) :
    ∃ b : Module.Basis Index ℤ_[p] (Integral A p),
      LinearMap.BilinForm.toMatrix b form = Matrix.J (Fin 2) ℤ_[p] := by
  let R := ℤ_[p]
  let M := Integral A p
  let : Module.Free R M := Module.Free.of_basis d.basis
  let : Module.Finite R M := Module.Finite.of_basis d.basis
  let y := d.basis (.inr 0)
  obtain ⟨x₀, hx₀⟩ := d.exists_unitPivot A form perfect (.inr 0)
  let x : M := -x₀
  have xy : form x y = -1 := by change form (-x₀) y = -1; rw [map_neg]; exact congrArg Neg.neg hx₀
  have yx : form y x = 1 := by rw [← alt.neg_eq x y, xy, neg_neg]
  let N := pairedComplement form x y
  let formN := form.restrict N
  have altN : formN.IsAlt := fun w => alt w.val
  have perfectN : Function.Surjective formN := pairedComplement_perfect form alt xy perfect
  have rankM : Module.finrank R M = 4 := by
    rw [Module.finrank_eq_card_basis d.basis]
    decide
  have rankN : Module.finrank R N = 2 := by
    have e := (pairedPlaneSplit form alt xy).finrank_eq
    change Module.finrank R M = Module.finrank R ((R × R) × N) at e
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, rankM] at e
    omega
  let bN := Module.finBasisOfFinrankEq R N rankN
  let v : N := bN 0
  obtain ⟨u, hu⟩ := perfectN (-bN.coord 0)
  have uv : formN u v = -1 := by
    rw [hu, LinearMap.neg_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same]
  have vu : formN v u = 1 := by rw [← altN.neg_eq u v, uv, neg_neg]
  let D := pairedComplement formN u v
  have rankD : Module.finrank R D = 0 := by
    have e := (pairedPlaneSplit formN altN uv).finrank_eq
    change Module.finrank R N = Module.finrank R ((R × R) × D) at e
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, rankN] at e
    omega
  have : Subsingleton D := Module.finrank_zero_iff.mp rankD
  have xu : form x u.val = 0 := u.property.1
  have xv : form x v.val = 0 := v.property.1
  have yu : form y u.val = 0 := u.property.2
  have yv : form y v.val = 0 := v.property.2
  have ux : form u.val x = 0 := by rw [← alt.neg_eq x u.val, xu, neg_zero]
  have vx : form v.val x = 0 := by rw [← alt.neg_eq x v.val, xv, neg_zero]
  have uy : form u.val y = 0 := by rw [← alt.neg_eq y u.val, yu, neg_zero]
  have vy : form v.val y = 0 := by rw [← alt.neg_eq y v.val, yv, neg_zero]
  have uv' : form u.val v.val = -1 := uv
  have vu' : form v.val u.val = 1 := vu
  let vectors : Index → M := Sum.elim ![x, u.val] ![y, v.val]
  have entries (i j : Index) : form (vectors i) (vectors j) = Matrix.J (Fin 2) R i j := by
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [vectors, Matrix.J, alt.self_eq_zero, xy, yx, xu, xv, yu, yv, ux,
        vx, uy, vy, uv', vu']
  let dual : Index → Module.Dual R M :=
    Sum.elim (fun i => form (vectors (.inr i))) (fun i => -form (vectors (.inl i)))
  have dualEntries (i j : Index) : dual i (vectors j) = if i = j then 1 else 0 := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp [dual, entries, Matrix.J, Matrix.one_apply]
  have independent : LinearIndependent R vectors :=
    LinearIndependent.of_pairwise_dual_eq_zero_one vectors dual
      (fun i j h => (dualEntries i j).trans (if_neg h))
      (fun i => by rw [dualEntries, if_pos rfl])
  have spans : Submodule.span R (Set.range vectors) = ⊤ := by
    apply top_unique
    intro z _
    let w := pairedProjection form alt xy z
    have hz : form y z • x + (-form x z) • y + w.val = z :=
      (pairedPlaneSplit form alt xy).left_inv z
    have hw : formN v w • u + (-formN u w) • v = w := by
      have e := (pairedPlaneSplit formN altN uv).left_inv w
      change formN v w • u + (-formN u w) • v + (pairedProjection formN altN uv w).val = w at e
      rw [Subsingleton.elim (pairedProjection formN altN uv w) (0 : D)] at e
      exact (add_zero _).symm.trans e
    have hw' : formN v w • u.val + (-formN u w) • v.val = w.val :=
      congrArg Subtype.val hw
    rw [← hz, ← hw']
    have mem (i : Index) : vectors i ∈ Submodule.span R (Set.range vectors) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hx : x ∈ Submodule.span R (Set.range vectors) := mem (.inl 0)
    have hy : y ∈ Submodule.span R (Set.range vectors) := mem (.inr 0)
    have hu' : u.val ∈ Submodule.span R (Set.range vectors) := mem (.inl 1)
    have hv : v.val ∈ Submodule.span R (Set.range vectors) := mem (.inr 1)
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
      (Submodule.smul_mem _ _ hy)) (Submodule.add_mem _ (Submodule.smul_mem _ _ hu')
      (Submodule.smul_mem _ _ hv))
  let b := Module.Basis.mk independent (ge_of_eq spans)
  refine ⟨b, ?_⟩
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, show b i = vectors i from Module.Basis.mk_apply _ _ i,
      show b j = vectors j from Module.Basis.mk_apply _ _ j]
  exact entries i j

/-- The Gram matrix in the first-level basis is obtained by congruence,
even when its chosen division lifts are different from the paired lifts. -/
theorem FirstLevel.gram_change (d : FirstLevel A p)
    (b : Module.Basis Index ℤ_[p] (Integral A p))
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p)) :
    LinearMap.BilinForm.toMatrix d.basis form =
      (LinearMap.toMatrix d.basis b LinearMap.id)ᵀ *
        LinearMap.BilinForm.toMatrix b form *
        LinearMap.toMatrix d.basis b LinearMap.id := by
  have h : form.comp LinearMap.id LinearMap.id = form := by ext x y; rfl
  rw [← LinearMap.BilinForm.toMatrix_comp b d.basis, h]

/-- The transpose of the primal change of basis intertwines the dual matrices. -/
theorem FirstLevel.dual_matrix_change (d : FirstLevel A p)
    (b : Module.Basis Index ℤ_[p] (Integral A p)) (g : Galois) :
    let C := (LinearMap.toMatrix d.basis b LinearMap.id).map (algebraMap ℤ_[p] ℚ_[p])
    matrixAction d.basis (action A) g * Cᵀ = Cᵀ * matrixAction b (action A) g := by
  let T := integralAction A p g⁻¹
  let C := LinearMap.toMatrix d.basis b LinearMap.id
  have h : C * LinearMap.toMatrix d.basis d.basis T =
      LinearMap.toMatrix b b T * C := by
    dsimp [C]
    rw [← LinearMap.toMatrix_comp d.basis d.basis b,
      ← LinearMap.toMatrix_comp d.basis b b, LinearMap.id_comp, LinearMap.comp_id]
  have dual := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul, Matrix.transpose_mul] at dual
  change integralDual d.basis (action A) g * Cᵀ =
    Cᵀ * integralDual b (action A) g at dual
  dsimp only
  rw [← scalar_extension, ← scalar_extension, ← Matrix.transpose_map,
    ← Matrix.map_mul, ← Matrix.map_mul, dual]

theorem primal_form_of_bilinear (b : Module.Basis Index ℤ_[p] (Integral A p))
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p))
    (gram : LinearMap.BilinForm.toMatrix b form = Matrix.J (Fin 2) ℤ_[p])
    (g : Galois) (q : ℤ_[p])
    (equivariant : ∀ x y, form (integralAction A p g x) (integralAction A p g y) = q * form x y) :
    (integralPrimal b (action A) g)ᵀ * Matrix.J (Fin 2) ℤ_[p] *
      integralPrimal b (action A) g = q • Matrix.J (Fin 2) ℤ_[p] := by
  let T := integralAction A p g
  have h : form.comp T T = q • form := by
    ext x y
    exact equivariant x y
  change (LinearMap.toMatrix b b T)ᵀ * _ * LinearMap.toMatrix b b T = _
  rw [← gram, ← LinearMap.BilinForm.toMatrix_comp b b, h]
  exact (LinearMap.BilinForm.toMatrix b).map_smul q form

/-- Pairing with an integral vector identifies its Galois transform in the dual
up to the inverse cyclotomic scalar. -/
theorem dual_evaluation_of_bilinear (form : LinearMap.BilinForm ℤ_[p] (Integral A p))
    (g : Galois) (u : ℤ_[p]ˣ)
    (equivariant : ∀ x y, form (integralAction A p g x) (integralAction A p g y) =
      (u : ℤ_[p]) * form x y) (x : Integral A p) :
    let scalar := Algebra.linearMap ℤ_[p] ℚ_[p]
    representation A p g (scalar.comp (form x)) =
      algebraMap ℤ_[p] ℚ_[p] (↑u⁻¹ : ℤ_[p]) •
        scalar.comp (form (integralAction A p g x)) := by
  let scalar := Algebra.linearMap ℤ_[p] ℚ_[p]
  let χ := algebraMap ℤ_[p] ℚ_[p]
  let T := integralAction A p
  apply LinearMap.ext
  intro y
  let z := T g⁻¹ y
  have yz : T g z = y := by
    change (T g) (T g⁻¹ y) = y
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [← yz]
  change representation A p g (scalar.comp (form x)) (T g z) =
    χ (↑u⁻¹) * χ (form (T g x) (T g z))
  rw [pairing A p g (scalar.comp (form x)) z, equivariant, map_mul, ← mul_assoc, ← map_mul,
    Units.inv_mul, map_one, one_mul]
  rfl

private theorem dual_form_of_primal {R : Type} [CommRing R] {P B : Four R}
    (left : B * P = 1) (right : P * B = 1) (u : Rˣ)
    (law : Pᵀ * Matrix.J (Fin 2) R * P = (u : R) • Matrix.J (Fin 2) R) :
    B * Matrix.J (Fin 2) R * Bᵀ = (↑u⁻¹ : R) • Matrix.J (Fin 2) R := by
  let J := Matrix.J (Fin 2) R
  have first : J * P = (u : R) • (Bᵀ * J) := calc
    J * P = Bᵀ * (Pᵀ * J * P) := by
      rw [← Matrix.mul_assoc Bᵀ, ← Matrix.mul_assoc Bᵀ, ← Matrix.transpose_mul, right,
        Matrix.transpose_one, Matrix.one_mul]
    _ = _ := by rw [law, Matrix.mul_smul]
  have second : -(B * P) = (u : R) • (B * J * Bᵀ * J) := calc
    -(B * P) = B * J * (J * P) := by
      rw [Matrix.mul_assoc B, ← Matrix.mul_assoc J, Matrix.J_squared, Matrix.neg_mul,
        Matrix.one_mul, Matrix.mul_neg]
    _ = _ := by rw [first, Matrix.mul_smul, ← Matrix.mul_assoc (B * J)]
  have third := congrArg (fun M : Four R => -(M * J)) second
  change -(-(B * P) * J) = -(((u : R) • (B * J * Bᵀ * J)) * J) at third
  rw [left, Matrix.neg_mul, Matrix.one_mul, neg_neg, Matrix.smul_mul,
    Matrix.mul_assoc (B * J * Bᵀ), Matrix.J_squared, Matrix.mul_neg, Matrix.mul_one,
    smul_neg, neg_neg] at third
  calc
    B * J * Bᵀ = (↑u⁻¹ : R) • ((u : R) • (B * J * Bᵀ)) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [← third]

/-- Contravariance inverts the similitude factor in the paired basis. -/
theorem matrixAction_form_of_bilinear (b : Module.Basis Index ℤ_[p] (Integral A p))
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p))
    (gram : LinearMap.BilinForm.toMatrix b form = Matrix.J (Fin 2) ℤ_[p])
    (g : Galois) (u : ℤ_[p]ˣ)
    (equivariant : ∀ x y, form (integralAction A p g x) (integralAction A p g y) =
      (u : ℤ_[p]) * form x y) :
    (matrixAction b (action A) g)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      matrixAction b (action A) g =
      algebraMap ℤ_[p] ℚ_[p] (↑u⁻¹ : ℤ_[p]) • Matrix.J (Fin 2) ℚ_[p] := by
  let P := integralPrimal b (action A)
  have left : P g⁻¹ * P g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have right : P g * P g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have law := dual_form_of_primal left right u
    (primal_form_of_bilinear A b form gram g u equivariant)
  have integralLaw : (integralDual b (action A) g)ᵀ * Matrix.J (Fin 2) ℤ_[p] *
      integralDual b (action A) g = (↑u⁻¹ : ℤ_[p]) • Matrix.J (Fin 2) ℤ_[p] := by
    simpa only [integralDual, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.transpose_transpose] using law
  rw [← scalar_extension, ← Deck.read_form, ← Deck.read_scalar, integralLaw]

variable {F : Type} [Field F] [NumberField F]

/-- The local matrix law in the convention used by `Deck.frobDeck`. -/
theorem frobenius_form_of_bilinear (b : Module.Basis Index ℤ_[p] (Integral A p))
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p))
    (gram : LinearMap.BilinForm.toMatrix b form = Matrix.J (Fin 2) ℤ_[p])
    (bad : Finset (Place F)) (v : Away F p bad)
    (equivariant : ∀ g x y,
      form (integralAction A p g x) (integralAction A p g y) =
        (cyclotomicCharacter Closure p g.toRingEquiv).val * form x y) :
    (localMatrix A b (placesFrob F p bad) v)ᵀ * Matrix.J (Fin 2) ℚ_[p] *
      localMatrix A b (placesFrob F p bad) v =
      (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p] := by
  let g := placesFrob F p bad v
  have h := matrixAction_form_of_bilinear A b form gram g
    (cyclotomicCharacter Closure p g.toRingEquiv) (equivariant g)
  change _ = cohomologicalMultiplier F p v.val • Matrix.J (Fin 2) ℚ_[p] at h
  rw [multiplier_value F p v.val v.property.1] at h
  exact h

/-- Feed a cyclotomically equivariant form in a paired basis to the adelic deck construction. -/
def frobeniusDeckOfBilinear (b : Module.Basis Index ℤ_[p] (Integral A p))
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p))
    (gram : LinearMap.BilinForm.toMatrix b form = Matrix.J (Fin 2) ℤ_[p])
    (bad : Finset (Place F)) (v : Away F p bad)
    (equivariant : ∀ g x y,
      form (integralAction A p g x) (integralAction A p g y) =
        (cyclotomicCharacter Closure p g.toRingEquiv).val * form x y) :=
  Deck.frobDeck A b bad v (frobenius_form_of_bilinear A b form gram bad v equivariant)

/-- Construct the paired basis and the deck element from a perfect alternating
Tate form with the cyclotomic action. -/
def FirstLevel.frobeniusDeckOfPerfectForm (d : FirstLevel A p)
    (form : LinearMap.BilinForm ℤ_[p] (Integral A p)) (alt : form.IsAlt)
    (perfect : Function.Surjective form)
    (bad : Finset (Place F)) (v : Away F p bad)
    (equivariant : ∀ g x y,
      form (integralAction A p g x) (integralAction A p g y) =
        (cyclotomicCharacter Closure p g.toRingEquiv).val * form x y) :=
  let paired := d.exists_pairedBasis A form alt perfect
  frobeniusDeckOfBilinear A paired.choose form paired.choose_spec bad v equivariant

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
