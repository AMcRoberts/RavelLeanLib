/- Ravel Project, various models
The order filtration of the common backward kernel. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StationaryPrefix
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => orbitQuotient A d.basis (H)

def loseDigits (m k t : ℕ) : (Y) (m+k) →+ (Y) (m+k) :=
  p^t • AddMonoidHom.id _

theorem lose_image (m k t : ℕ) (le : t ≤ k) :
    Nat.card ((lost A d m k).map (loseDigits A d m k t)) = lossCount A d (m+t) (k-t) := by
  have eq : (lost A d m k).map (loseDigits A d m k t) =
      (torsionQuad (p:=p) A (k-t)).map ((Q) (m+k)) := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨p^t • x,?_,map_nsmul _ _ _⟩
      change p^(k-t) • (p^t • x) = 0
      rw [← mul_smul,← pow_add,Nat.sub_add_cancel le]
      exact hx
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,hu⟩ := lift_quad A d (k-t) x hx
      change strand A u (k-t) = x at hu
      refine ⟨_,⟨strand A u k,strand_kill A u k,rfl⟩,?_⟩
      change p^t • (Q) (m+k) (strand A u k) = _
      rw [← map_nsmul,← hu]
      exact congrArg _ (by simpa only [Nat.sub_add_cancel le] using strand_drop A u t (k-t))
  rw [eq]
  exact congrArg (fun j => Nat.card ((torsionQuad (p:=p) A (k-t)).map ((Q) j)))
    (show m+k = m+t+(k-t) by omega)

theorem loss_order_count {M r : ℕ} (growth : ∀ m ≥ M, ∀ k, lossCount A d m k = p^(r*k))
    (m k t : ℕ) (hm : M ≤ m) (le : t ≤ k) :
    Nat.card {x : lost A d m k // p^t • x.val = 0} = p^(r*t) := by
  let S := lost A d m k
  let f := loseDigits A d m k t
  have e := (f.ker.addSubgroupOf S).index_mul_card
  have index : (f.ker.addSubgroupOf S).index = p^(r*(k-t)) :=
    (AddSubgroup.relIndex_ker S f).trans ((lose_image A d m k t le).trans
      (growth (m+t) (by omega) _))
  rw [index,show Nat.card S = p^(r*k) from growth m hm k] at e
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos (r*(k-t)))
  rw [← pow_add,← Nat.mul_add,Nat.sub_add_cancel le]
  exact e

theorem loss_order_power (m k : ℕ) (x : lost A d m k) :
    ∃ t ≤ k, addOrderOf x.val = p^t := by
  apply (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
  apply addOrderOf_dvd_of_nsmul_eq_zero
  obtain ⟨v,hv,e⟩ := x.property
  rw [← e,← map_nsmul,show p^k • v = 0 from hv,map_zero]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
