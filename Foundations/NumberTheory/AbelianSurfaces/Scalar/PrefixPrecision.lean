/- Ravel Project, various models
Information loss on a placed match. No linearity of the decoder is needed. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StationaryPrefix
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (σ : Subst n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "U" => Index → Integral A p
local notation "V" => Fin n → ℤ
local notation "O" => ℤ_[p]

theorem strand_integer (u : U) (z : ℤ) (l : ℕ) :
    strand A (z • u) l = z • strand A u l := by
  funext i
  simp only [strand,Pi.smul_apply]
  simpa only [Int.cast_smul_eq_zsmul] using eval_integer A z (u i) l

theorem phase_integer (u : U) (z : ℤ) (b : Fin n) (s : ℕ) (c : O) (m l : ℕ) (v : V) :
    positionPhase A d (z • u) σ b s c m 0 l v =
    positionPhase A d u σ b s c m 0 l (z • v) := by
  have e : liftedDigit A d (z • u) s c m 0 l = z • liftedDigit A d u s c m 0 l := by
    rw [liftedDigit,liftedDigit,← map_zsmul,← strand_integer]
    congr 2
    funext i
    simp only [Pi.smul_apply]
    exact smul_comm _ _ _
  simp only [positionPhase,AddMonoidHom.coe_mk,ZeroHom.coe_mk,mulVec_smul,Pi.smul_apply,e,
    smul_eq_mul]
  rw [← mul_smul,mul_comm]

theorem placed_zero (u : U) (b : Fin n) (s : ℕ) (c : O)
    (h : (σ.mat.det : O)*c = (p:O)^s) (m j l : ℕ) (hl : l ≤ j) (v : V) :
    positionPhase A d u σ b s c m 0 l (σ.mat^j *ᵥ v) = 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,← mulVec_mulVec,phase_iter A d u σ b s c h]
  have e : strand A u 0 = 0 := funext fun i => (u i).property.1
  rw [e,map_zero,smul_zero]

/-- The positions are precisely those of aligned descendants.
The observer is given every row, every integer seed, and every precision
up to the indicated excess over the geometric refinement. -/
def placedData (s : ℕ) (c : O) (m j L : ℕ) (u : U) :=
  fun (l : Fin (j+L+1)) (b : Fin n) (v : V) =>
    positionPhase A d u σ b s c m 0 l.val (σ.mat^j *ᵥ v)

theorem placed_blind (s : ℕ) (c : O) (h : (σ.mat.det : O)*c = (p:O)^s)
    (m j L : ℕ) (u : U) :
    placedData σ A d s c m j L (σ.mat.det^L • u) =
      placedData σ A d s c m j L 0 := by
  funext l b v
  unfold placedData
  rw [phase_integer]
  have e : σ.mat.det^L • (σ.mat^j *ᵥ v) =
      σ.mat^(j+L) *ᵥ ((σ.mat^L).adjugate *ᵥ v) := by
    rw [pow_add,← mulVec_mulVec,mulVec_mulVec v (σ.mat^L) (σ.mat^L).adjugate,
      mul_adjugate,det_pow,smul_mulVec,one_mulVec,mulVec_smul]
  rw [e,placed_zero σ A d u b s c h m (j+L) l.val (by omega)]
  have z := phase_integer σ A d u 0 b s c m l.val (σ.mat^j *ᵥ v)
  rw [zero_smul,zero_smul,map_zero] at z
  exact z.symm

theorem necessary_precision (fail : ¬ uniformFrames A d.basis) (s : ℕ) (c : O)
    (h : (σ.mat.det : O)*c = (p:O)^s) (m j L k : ℕ)
    (reads : ∀ x y : U, placedData σ A d s c m j L x = placedData σ A d s c m j L y →
      (Q) m (strand A x k) = (Q) m (strand A y k)) :
    (p:ℤ)^k ∣ σ.mat.det^L := by
  obtain ⟨u,order⟩ := strand_order A d fail
  cases k with
  | zero => simp
  | succ k =>
    have eq := reads _ _ (placed_blind σ A d s c h m j L u)
    have z : strand A (p:=p) 0 (k+1) = 0 := rfl
    rw [strand_integer,map_zsmul,z,map_zero,← addOrderOf_dvd_iff_zsmul_eq_zero,
      order,Int.natCast_pow] at eq
    exact eq
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
