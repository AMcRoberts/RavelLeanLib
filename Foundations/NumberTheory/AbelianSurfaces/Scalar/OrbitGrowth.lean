/- Ravel Project, various models
An expanding Frobenius determinant forces new finite actions beyond
every cutoff. The place is the same one used for the spin reading. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitTaylor
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
noncomputable section

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p)

theorem stage_trivial_down (n : ℕ) (g : Galois)
    (h : stageAction A d.basis (n+1) g = 1) :
    stageAction A d.basis n g = 1 := by
  apply Equiv.ext
  intro y
  obtain ⟨z,rfl⟩ := onto_down A d.basis n y
  rw [← equivariant_down,h]
  rfl

theorem all_trivial (g : Galois)
    (h : ∀ n, stageAction A d.basis n g = 1) :
    matrixAction d.basis (action A) g = 1 := by
  have eq : integralDual d.basis (action A) g = 1 := by
    ext i j
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have inv : stageAction A d.basis n g⁻¹ = 1 := by rw [map_inv,h,inv_one]
    let y : Stage A d.basis n := ⟨_,(1:Galois),rfl⟩
    have e : stageAction A d.basis n g⁻¹ y = y := by rw [inv]; rfl
    have snap : snapshot A d.basis n g⁻¹ = snapshot A d.basis n (1:Galois)⁻¹ := by
      rw [inv_one,← mul_one g⁻¹]
      funext l
      rw [snapshot_mul]
      exact congrArg (fun z : Stage A d.basis n => z.val l) e
    have t := (snapshot_iff_dual A d.basis n g 1).mp snap
    unfold dualAt at t
    rw [map_one] at t
    exact congrArg (fun M => M i j) t
  rw [← scalar_extension,eq]
  exact (algebraMap ℤ_[p] ℚ_[p]).mapMatrix.map_one

theorem new_above (g : Galois) (q : ℕ) (big : 1 < q)
    (det : (matrixAction d.basis (action A) g).det = (q:ℚ_[p])^2)
    (N : ℕ) : ∃ n ≥ N, NewAction A d.basis n := by
  by_contra! stuck
  let m := Fintype.card (Equiv.Perm (Stage A d.basis N))
  have pos : 0 < m := Fintype.card_pos
  have start : stageAction A d.basis N (g^m) = 1 := by
    rw [map_pow]
    exact pow_card_eq_one
  have high (n : ℕ) (hn : N ≤ n) : stageAction A d.basis n (g^m) = 1 := by
    induction n,hn using Nat.le_induction with
    | base => exact start
    | succ n hn ih => exact of_not_not fun ne => stuck n hn ⟨g^m,ih,ne⟩
  have low (n : ℕ) (hn : n ≤ N) : stageAction A d.basis n (g^m) = 1 := by
    induction hn using Nat.decreasingInduction with
    | self => exact start
    | of_succ n _ ih => exact stage_trivial_down A d n _ ih
  have h := all_trivial A d (g^m) fun n =>
    (le_total n N).elim (low n) (high n)
  have e := congrArg Matrix.det h
  rw [map_pow,Matrix.det_pow,det,det_one] at e
  have z : (q^2)^m = 1 := by exact_mod_cast e
  exact (one_lt_pow₀ (one_lt_pow₀ big (by decide : (2:ℕ) ≠ 0)) pos.ne').ne' z

variable {F : Type} [Field F] [NumberField F] (bad : Finset (Place F)) (v : Away F p bad)
    (polarized : (localMatrix A d.basis (placesFrob F p bad) v)ᵀ *
      Matrix.J (Fin 2) ℚ_[p] * localMatrix A d.basis (placesFrob F p bad) v =
      (placesNorm F p bad v : ℚ_[p]) • Matrix.J (Fin 2) ℚ_[p])

include polarized in
theorem frob_growth (N : ℕ) : ∃ n ≥ N, NewAction A d.basis n :=
  new_above A d (placesFrob F p bad v) (placesNorm F p bad v) (cardinal_gt_one F v.val)
    (Spin.multiplier_det _ _ (by exact_mod_cast (positive F p bad v).ne') polarized) N

include polarized in
theorem cofinal_return {R E : Type} [CommRing R] [Algebra ℚ R] [IsDomain R]
    [IsNoetherianRing R] [Field E] (π : R →+* E) (onto : Function.Surjective π)
    (N : ℕ) :
    ∃ n ≥ N, ∃ y : Stage A d.basis (n+1) → E, y ≠ 0 ∧
      (projOp A d.basis n R).map π *ᵥ y = 0 := by
  obtain ⟨n,hn,h⟩ := frob_growth A d bad v polarized N
  exact ⟨n,hn,orbit_return A d.basis n R π onto h⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
