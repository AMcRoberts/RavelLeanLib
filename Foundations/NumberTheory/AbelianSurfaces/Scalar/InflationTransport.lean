/- Ravel Project, various models
How the two operations act on the same Laurent moment. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticLoop
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
open PisotSpec.NonunitReturnSeparation Matrix
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}
theorem inflation_moment (len : sigma.LengthVec beta ell) (j : ℕ)
    {X : Fin n → Lau n} (cl : bd X = 0) :
    moment ell (infl sigma j X) =
      beta^j • (((sigma.mat^j).map (Int.castRingHom ℝ)) *ᵥ moment ell X) := by
  funext i
  have t := NoRealTrap.moment_infl len j cl (Pi.single i 1)
  have one (v : Fin n → ℤ) : observedLength (Pi.single i 1) v = (v i : ℝ) := by
    simp [observedLength,Pi.single_apply]
  simp only [one,Matrix.mulVec_single] at t
  simpa [Pi.single_apply,Matrix.mulVec,dotProduct] using t

theorem inflation_reflects (len : sigma.LengthVec beta ell) (det : sigma.mat.det ≠ 0)
    (hb : 1 < beta) (j : ℕ) {X Y : Fin n → Lau n} (cx : bd X = 0) (cy : bd Y = 0)
    (e : moment ell (infl sigma j X) = moment ell (infl sigma j Y)) :
    moment ell X = moment ell Y := by
  let R := (sigma.mat^j).map (Int.castRingHom ℝ)
  have nz : R.det ≠ 0 := by
    change ((Int.castRingHom ℝ).mapMatrix (sigma.mat^j)).det ≠ 0
    rw [← RingHom.map_det,Matrix.det_pow,map_pow]
    exact pow_ne_zero _ (by simpa using det)
  rw [inflation_moment len j cx,inflation_moment len j cy] at e
  have eq : R *ᵥ moment ell X = R *ᵥ moment ell Y := by
    funext i
    exact mul_left_cancel₀ (pow_ne_zero j (zero_lt_one.trans hb).ne') (congrFun e i)
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_vecMul_eq_zero (M := Rᵀ) (by rwa [det_transpose])
  rw [Matrix.vecMul_transpose,Matrix.mulVec_sub,eq,sub_self]

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (m k : ℕ) (le : M+k ≤ m)
local notation "T" => cutTransport A d hm m k le
local notation "C" => fullCut A d m k

theorem moment_factors (len : sigma.LengthVec beta ell) (det : sigma.mat.det ≠ 0)
    (hb : 1 < beta) (X : (C) → Fin n → Lau n) (cl : ∀ x, bd (X x) = 0)
    (step : ∀ x, moment ell (X ((T) 1 x)) = moment ell (infl sigma 1 (X x))) (x : C) :
    moment ell (X x) = moment ell (X ((T) k x)) := by
  have go (i : ℕ) : moment ell (X ((T) i x)) = moment ell (X ((T) k x)) →
      moment ell (X x) = moment ell (X ((T) k x)) := by
    induction i with
    | zero => rw [transport_zero]; exact id
    | succ i ih =>
      intro e
      apply ih
      apply inflation_reflects len det hb 1 (cl _) (cl _)
      rw [← step,← step,← transport_add,← transport_add,add_comm 1 i,
        transport_stop A d hm m k le (1+k) (by omega)]
      exact e
  exact go k rfl
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
