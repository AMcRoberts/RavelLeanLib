/- Ravel Project, various models
Extend the parent phase to every integer child position. Clear the
p-adic denominator once for the entire refinement. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierProjection
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec Betti CategoryTheory AlgebraicGeometry Matrix
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
local notation "V" => Fin n → ℤ
local notation "O" => ℤ_[p]
local notation "K" => ℚ_[p]

theorem clear_multiplier (z : ℤ) (nz : z ≠ 0) :
    ∃ s : ℕ, ∃ c : O, (z : O)*c = (p : O)^s := by
  obtain ⟨s,c,h⟩ := scalar_clear (p := p) (z : K)⁻¹
  refine ⟨s,c,?_⟩
  apply FaithfulSMul.algebraMap_injective (O) (K)
  rw [map_mul,map_intCast,h,map_pow,map_natCast]
  have hz : (z : K) ≠ 0 := by exact_mod_cast nz
  field_simp

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)
variable (x : Index → Integral A p) (sigma : Subst n) (b : Fin n)

def liftedDigit (s : ℕ) (c : O) (m t k : ℕ) : (Y) m :=
  (Q) m (strand A (fun i => c^k • x i) (t+s*k))

theorem digit_step (s : ℕ) (c : O) (h : (sigma.mat.det : O)*c = (p : O)^s)
    (m t k : ℕ) :
    sigma.mat.det • liftedDigit A d x s c m t (k+1) = liftedDigit A d x s c m t k := by
  rw [liftedDigit,liftedDigit,← map_zsmul]
  congr 1
  funext i
  change sigma.mat.det • (c^(k+1) • x i : Integral A p).val (t+s*(k+1)) =
    (c^k • x i : Integral A p).val (t+s*k)
  rw [← eval_integer,pow_succ',← mul_smul,← mul_assoc,h,mul_smul,← Nat.cast_pow,
    Tate.eval_nat,Nat.mul_succ,← Nat.add_assoc,Tate.drop]

def positionPhase (s : ℕ) (c : O) (m t k : ℕ) : (V) →+ (Y) m where
  toFun v := ((sigma.mat.adjugate ^ k *ᵥ v) b) • liftedDigit A d x s c m t k
  map_zero' := by rw [mulVec_zero,Pi.zero_apply]; exact zero_smul ℤ (liftedDigit A d x s c m t k)
  map_add' u v := by rw [mulVec_add,Pi.add_apply]; exact add_smul ((sigma.mat.adjugate ^ k *ᵥ u) b : ℤ) ((sigma.mat.adjugate ^ k *ᵥ v) b : ℤ) (liftedDigit A d x s c m t k)

local notation "P" => positionPhase A d x sigma b

theorem phase_zero (s : ℕ) (c : O) (m t : ℕ) (v : V) :
    (P) s c m t 0 v = v b • (Q) m (strand A x t) := by
  simp [positionPhase,liftedDigit]

theorem phase_step (s : ℕ) (c : O) (h : (sigma.mat.det : O)*c = (p : O)^s)
    (m t k : ℕ) (v : V) :
    (P) s c m t (k+1) (sigma.mat *ᵥ v) = (P) s c m t k v := by
  change ((sigma.mat.adjugate ^ (k+1) *ᵥ (sigma.mat *ᵥ v)) b) • liftedDigit A d x s c m t (k+1) =
    ((sigma.mat.adjugate ^ k *ᵥ v) b) • liftedDigit A d x s c m t k
  rw [pow_succ,mulVec_mulVec,mul_assoc,adjugate_mul,← mulVec_mulVec,smul_mulVec,one_mulVec,
    mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_comm,mul_smul,digit_step A d x sigma s c h]

theorem phase_iter (s : ℕ) (c : O) (h : (sigma.mat.det : O)*c = (p : O)^s)
    (m t k : ℕ) (v : V) :
    (P) s c m t k (sigma.mat^k *ᵥ v) = v b • (Q) m (strand A x t) := by
  induction k with
  | zero => rw [pow_zero,one_mulVec,phase_zero]
  | succ k ih => rw [pow_succ',← mulVec_mulVec,phase_step A d x sigma b s c h,ih]

theorem phase_back (s : ℕ) (c : O) (m t k j : ℕ) (v : V) :
    backRead A d m j ((P) s c (m+j) (t+j) k v) = (P) s c m t k v := by
  simp only [positionPhase,AddMonoidHom.coe_mk,ZeroHom.coe_mk,liftedDigit,map_zsmul]
  rw [back_read,show t+j+s*k = t+s*k+j by omega,strand_drop]

theorem phase_balance (s : ℕ) (c : O) (h : (sigma.mat.det : O)*c = (p : O)^s)
    (m t k : ℕ) (u v : V) :
    (P) s c m t k (combineHistory sigma k u v) =
      u b • (Q) m (strand A x t) + (P) s c m t k v := by
  rw [combineHistory,map_add,phase_iter A d x sigma b s c h]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
