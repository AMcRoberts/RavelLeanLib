/- Ravel Project, various models
Carry terms on original matrices and the raw-order representative of
the first nonscalar geometric correction. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceSupport

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "I" => integralWords A d.basis H
local notation "K" => orbitKernel A d.basis H
local notation "Q" => projectOrbit A d.basis H
local notation "Y" => principalOrbit A d
local notation "π" => carrierMatrix A d

private theorem integralWords_into_inside : I ≤ (inside D).toSubmodule := by
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change integralCast p (integralDual d.basis (action A) g.val) ∈ D
  exact Algebra.subset_adjoin ⟨g,rfl⟩

private theorem targetKernel_words (t : ℕ) :
    (K) t ≤ (I).toAddSubgroup.map (pointsHom A d.basis t) := by
  rw [orbitKernel, AddSubgroup.closure_le]
  rintro _ ⟨g,rfl⟩
  refine ⟨integralDual d.basis (action A) g.val⁻¹, Submodule.subset_span ⟨g⁻¹,rfl⟩,?_⟩
  change matrixPoints A d.basis t (integralDual d.basis (action A) g.val⁻¹) =
    snapshot A d.basis t g.val
  rw [matrix_orbit,inv_inv]

set_option maxHeartbeats 400000 in
/-- The normalized return has a representative in the raw order at the
actual target precision. Subtracting its scalar term and dividing by p²
places the remainder in the saturation, with p² times it still in the
raw order. -/
theorem backward_raw_filtered_correction (sc : scalarEndomorphisms A) (l j : ℕ)
    (f : (Y) (2+l+j) ⟶ (Y) (2+l)) [IsMonHom f] :
    ∃ (E : Four ℤ) (a : ℤ) (B C : Four O), B ∈ inside D ∧ (p : O)^2 • B ∈ I ∧
      E.map (Int.castRingHom O) = (a : O) • (1 : Four O) + (p : O)^2 • B +
        (p : O)^(2+l) • C ∧
      ∀ x : Quad A, quotientReading A d f ((Q) (2+l+j) x) =
        (Q) (2+l) (p^j • integerTupleMap A E x) := by
  let t := 2+l
  obtain ⟨E,law⟩ := backward_return_normalized_matrix A d sc t j f
  obtain ⟨a,F,hF⟩ := normalizedTraceProbe_scalar_mod_two A d l j f E law
  let x := matrixPoints A d.basis t (1 : Four O)
  have base : x ∈ (K) t := by
    change matrixPoints A d.basis t (1 : Four O) ∈ (K) t
    rw [← map_one (integralDual d.basis (action A)), matrix_orbit]
    exact AddSubgroup.subset_closure ⟨1,by simp⟩
  obtain ⟨y,hy,hxy⟩ := (depth_drop A d t j x).mp base
  have e := law y
  rw [(project_zero A d.basis H _ _).mpr hy,map_zero,← map_nsmul,hxy] at e
  have hit := (project_zero A d.basis H _ _).mp e.symm
  rw [show x = matrixPoints A d.basis t (1 : Four O) from rfl,
    integerTupleMap_matrixPoints,mul_one] at hit
  obtain ⟨R,hR,hRP⟩ := targetKernel_words A d t hit
  obtain ⟨C,hC⟩ := matrix_congruence A d.basis hRP.symm
  let B := F - (p : O)^l • C
  have rawEq : R = (a : O) • (1 : Four O) + (p : O)^2 • B := by
    have h := hC.symm.trans hF
    change R + (p : O)^(2+l) • C = (a : O) • (1 : Four O) + (p : O)^2 • F at h
    rw [pow_add, mul_smul] at h
    simp only [B, smul_sub]
    calc
      R = (R + (p : O)^2 • (p : O)^l • C) - (p : O)^2 • (p : O)^l • C := by abel
      _ = _ := by rw [h]; abel
  have one : (1 : Four O) ∈ I :=
    Submodule.subset_span ⟨1,map_one ((integralDual d.basis (action A)).comp (H).subtype)⟩
  have raw : (p : O)^2 • B ∈ I := by
    have h := (I).sub_mem hR ((I).smul_mem (a : O) one)
    rwa [rawEq, add_sub_cancel_left] at h
  exact ⟨E,a,B,C,inside_cancel D B 2 (integralWords_into_inside A d raw),
    raw,hC.trans (by rw [rawEq]),law⟩

section Splitting

variable {F : Type} [CommRing F] {V : Type*} [AddCommGroup V] [Module F V]
variable (R : Subalgebra F (Four F)) (read : Four F →ₗ[F] V)

private theorem split_matrix_action (ker : read.ker = R.toSubmodule)
    (s : V →ₗ[F] Four F) (split : read.comp s = LinearMap.id)
    (B X : Four F) (hB : B ∈ R) :
    read (B * X) = read (B * s (read X)) := by
  have h : X - s (read X) ∈ R.toSubmodule := by
    rw [← ker, LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun split (read X)).symm
  have h' : B * (X - s (read X)) ∈ R.toSubmodule := R.mul_mem hB h
  rw [← ker, LinearMap.mem_ker,mul_sub,map_sub,sub_eq_zero] at h'
  exact h'

/-- The carry induced by a left action belongs to the saturated algebra.
Acting on the product's quotient component requires both the new
quotient component of the first input and the mixed carry. -/
theorem carrier_left_action_carry (ker : read.ker = R.toSubmodule)
    (s : V →ₗ[F] Four F) (split : read.comp s = LinearMap.id)
    (B : Four F) (x y : V) :
    let x' := read (B * s x)
    let C := B * s x - s x'
    C ∈ R.toSubmodule ∧
      read (B * (s x * s y)) = read (s x' * s y) + read (C * s y) := by
  dsimp only
  constructor
  · rw [← ker,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun split _).symm
  · rw [sub_mul,map_sub,← mul_assoc]
    abel

/-- Moving an actual coefficient between the two independent inputs
also moves their algebra carries. The quotient-only comparison leaves
the displayed two mixed terms. -/
theorem carrier_carry_balance (ker : read.ker = R.toSubmodule)
    (s : V →ₗ[F] Four F) (split : read.comp s = LinearMap.id)
    (B : Four F) (x y : V) :
    let x' := read (s x * B)
    let y' := read (B * s y)
    let L := s x * B - s x'
    let M := B * s y - s y'
    L ∈ R.toSubmodule ∧ M ∈ R.toSubmodule ∧
      read (s x' * s y) - read (s x * s y') =
        read (s x * M) - read (L * s y) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [← ker,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun split _).symm
  · rw [← ker,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun split _).symm
  · rw [mul_sub,sub_mul,map_sub,map_sub,mul_assoc (s x) B (s y)]
    abel

/-- Changing the lift of either quotient input changes the quotient
carry by the two mixed actions. The product of the two changes belongs
to the action algebra and only contributes to the algebra component. -/
theorem carrier_product_change_section (ker : read.ker = R.toSubmodule)
    (s δ : V →ₗ[F] Four F) (ann : ∀ x, δ x ∈ R.toSubmodule) (x y : V) :
    let T := s x * s y
    let T' := (s + δ) x * (s + δ) y
    let inc := read (δ x * s y) + read (s x * δ y)
    read T' = read T + inc ∧
      T' - (s + δ) (read T') =
        (T - s (read T)) +
          (δ x * s y - s (read (δ x * s y))) +
          (s x * δ y - s (read (s x * δ y))) + δ x * δ y - δ (read T + inc) := by
  dsimp only
  have vanish : read (δ x * δ y) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [ker]
    exact R.mul_mem (ann x) (ann y)
  have exp : (s + δ) x * (s + δ) y =
      s x * s y + δ x * s y + s x * δ y + δ x * δ y := by
    simp only [LinearMap.add_apply,add_mul,mul_add]
    abel
  have h : read ((s + δ) x * (s + δ) y) = read (s x * s y) +
      (read (δ x * s y) + read (s x * δ y)) := by
    rw [exp,map_add,map_add,map_add,vanish,add_zero,add_assoc]
  refine ⟨h,?_⟩
  rw [h,exp,LinearMap.add_apply]
  simp only [map_add]
  abel

end Splitting

/-- The quotient used to split the residue multiplication tensor is
the first stable quotient, with the carrier rank as its dimension. -/
theorem residue_carrier_dimensions :
    let R := (residueTraceAlgebra A d).toSubmodule
    Module.finrank (ZMod p) (Four (ZMod p) ⧸ R) = carrierRank A d ∧
      Module.finrank (ZMod p) R = 16 - carrierRank A d := by
  let R := (residueTraceAlgebra A d).toSubmodule
  obtain ⟨_,r,_,_,_,_,count,⟨basis⟩,_⟩ := carrier_rank A d
  have hr : carrierRank A d = r := by
    rw [carrierRank, Module.finrank_eq_card_basis basis, Fintype.card_fin]
  classical
  let : Fintype R := Fintype.ofFinite R
  have bal := stable_balance A d
  change Nat.card (stableLayer A d 1) * Nat.card R = p^16 at bal
  have ca : Fintype.card R = Fintype.card (ZMod p) ^ Module.finrank (ZMod p) R :=
    Module.card_eq_pow_finrank
  rw [count, show Nat.card R = Fintype.card R from Nat.card_eq_fintype_card,
    ca, ZMod.card, ← pow_add] at bal
  have dim := Nat.pow_right_injective (Fact.out : p.Prime).two_le bal
  have sum := R.finrank_quotient_add_finrank
  rw [Module.finrank_matrix] at sum
  simp only [Index, Fintype.card_sum, Fintype.card_fin, Module.finrank_self, mul_one] at sum
  change Module.finrank (ZMod p) (Four (ZMod p) ⧸ R) = carrierRank A d ∧
    Module.finrank (ZMod p) R = 16 - carrierRank A d
  rw [hr]
  omega

/-- A postprocessing of the quotient that vanishes on the mixed block
vanishes on every quotient input. The single test with the identity
in the action algebra already gives this conclusion. -/
theorem carrier_mixed_block_determines_read {V : Type*} [AddCommGroup V] [Module O V]
    (s : StableTate A d →ₗ[O] Four O) (split : (π).comp s = LinearMap.id)
    (read : StableTate A d →ₗ[O] V)
    (vanishes : ∀ B : Four O, B ∈ inside D → ∀ x : StableTate A d,
      read (π (B * s x)) = 0) :
    read = 0 := by
  ext x
  have h := vanishes 1 (inside D).one_mem x
  rw [one_mul, show π (s x) = x from LinearMap.congr_fun split x] at h
  exact h

/-- The scalar term and the first nonscalar normalized term both act
on the same carrier component of the original product. The error is
at the full target precision, rather than at the divided precision. -/
theorem backward_carry_filtered (sc : scalarEndomorphisms A) (l j : ℕ)
    (f : (Y) (2+l+j) ⟶ (Y) (2+l)) [IsMonHom f]
    (s : StableTate A d →ₗ[O] Four O) (split : (π).comp s = LinearMap.id) :
    ∃ (E : Four ℤ) (a : ℤ) (B C : Four O), B ∈ inside D ∧ (p : O)^2 • B ∈ I ∧
      (∀ x : Quad A, quotientReading A d f ((Q) (2+l+j) x) =
        (Q) (2+l) (p^j • integerTupleMap A E x)) ∧
      ∀ X Z : Four O, π (E.map (Int.castRingHom O) * (X * Z)) =
        (a : O) • π (X * Z) + (p : O)^2 • π (B * s (π (X * Z))) +
          (p : O)^(2+l) • π (C * (X * Z)) := by
  obtain ⟨E,a,B,C,hB,raw,e,law⟩ := backward_raw_filtered_correction A d sc l j f
  refine ⟨E,a,B,C,hB,raw,law,fun X Z => ?_⟩
  rw [e,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,one_mul,
    map_add,map_add,map_smul,map_smul,map_smul,
    split_matrix_action (inside D) (π) (carrier_kernel A d) s split B _ hB]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
