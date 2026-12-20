/- Ravel Project, various models
Exact common kernel of every backward homomorphism on geometric points.
The canonical arrow attains this minimum without a degree assumption. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.DepthReturn
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ReturnCost
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => principalOrbit A d
local notation "V" => orbitQuotient A d.basis (H)

def torsionQuad (r : ℕ) : AddSubgroup (Quad A) :=
  (p^r • AddMonoidHom.id (Quad A) : Quad A →+ Quad A).ker

include d in
theorem quad_finite (k : ℕ) : Set.Finite (torsionQuad (p := p) A k : Set (Quad A)) := by
  apply (Set.Finite.pi' (fun _ : Index => torsion_levels A d k)).subset
  intro x hx i
  exact congrFun (show p^k • x = 0 from hx) i

def lost (m k : ℕ) : AddSubgroup ((V) (m+k)) :=
  (torsionQuad (p := p) A k).map ((Q) (m+k))

theorem lost_finite (m k : ℕ) : Finite (lost A d m k) :=
  (quad_finite A d k).image ((Q) (m+k))

def backRead (m k : ℕ) := quotientReading A d (backward A d m k)

theorem back_read (m k : ℕ) (x : Quad A) :
    backRead A d m k ((Q) (m+k) x) = (Q) m (p^k • x) := by
  apply (geometricGroupEquiv A d (H) m).injective
  let e := geometricGroupEquiv A d (H) m
  let z := pointProjection A d (H) (m+k) x
  change e (e.symm (Additive.ofMul (z.toMul ≫ backward A d m k))) =
    pointProjection A d (H) m (p^k • x)
  rw [AddEquiv.apply_symm_apply,map_nsmul]
  have h : z.toMul = (framePoints A x).toMul ≫ forwardOver A d (H) (m+k) :=
    point_projection_map A d (H) (m+k) x
  rw [h,backward_on_test]
  exact congrArg Additive.ofMul (congrArg (· ^ (p^k)) (point_projection_map A d (H) m x).symm)

theorem exact_loss (m k : ℕ) : (backRead A d m k).ker = lost A d m k := by
  ext y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective ((K) (m+k)) y
  change backRead A d m k ((Q) (m+k) x) = 0 ↔ _
  rw [back_read,project_zero,depth_drop A d m k]
  constructor
  · rintro ⟨z,hz,e⟩
    have eq := (project_zero A d.basis (H) _ _).mpr hz
    exact ⟨x-z,show p^k • (x-z) = 0 by rw [smul_sub,e,sub_self],
      by rw [map_sub,eq,sub_zero]; rfl⟩
  · rintro ⟨z,hz,e⟩
    change p^k • z = 0 at hz
    change (Q) (m+k) z = (Q) (m+k) x at e
    exact ⟨x-z,(project_zero A d.basis _ _ _).mp (by rw [map_sub,e,sub_self]),
      by rw [smul_sub,hz,sub_zero]⟩

theorem common_loss (sc : scalarEndomorphisms A) (m k : ℕ) (x : (V) (m+k)) :
    (∀ f : (Y) (m+k) ⟶ (Y) m, ∀ [IsMonHom f], quotientReading A d f x = 0) ↔
      x ∈ lost A d m k := by
  constructor
  · intro h
    rw [← exact_loss]
    exact h (backward A d m k)
  · rintro ⟨v,hv,rfl⟩ f _
    exact return_annihilates A d sc m k f v hv

theorem back_step (r k : ℕ) :
    ((torsionQuad (p := p) A (k+1)).map ((Q) (r+1))).map (backRead A d r 1) =
      (torsionQuad (p := p) A k).map ((Q) r) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    have eq := back_read A d r 1 x
    rw [pow_one] at eq
    exact ⟨p • x,show p^k • (p • x) = 0 by rw [← mul_smul,← pow_succ]; exact hx,eq.symm⟩
  · rintro ⟨x,hx,rfl⟩
    let y : Quad A := fun i => d.divide (x i)
    have e : p • y = x := funext fun i => d.right (x i)
    have h : p^(k+1) • y = 0 := by rw [pow_succ,mul_smul,e]; exact hx
    exact ⟨(Q) (r+1) y,⟨y,h,rfl⟩,by rw [back_read,pow_one,e]⟩

theorem loss_restrict (m k : ℕ) :
    (lost A d m (k+1)).map (backRead A d (m+k) 1) = lost A d m k :=
  back_step A d (m+k) k

theorem step_in_loss (m k : ℕ) :
    (backRead A d (m+k) 1).ker ≤ lost A d m (k+1) := by
  rw [exact_loss]
  rintro _ ⟨x,hx,rfl⟩
  change p^1 • x = 0 at hx
  rw [pow_one] at hx
  exact ⟨x,show p^(k+1) • x = 0 by rw [pow_succ,mul_smul,hx,smul_zero],rfl⟩

def lossCount (m k : ℕ) := Nat.card (lost A d m k)

theorem loss_step (m k : ℕ) :
    lossCount A d m (k+1) = lossCount A d m k * lossCount A d (m+k) 1 := by
  let F := backRead A d (m+k) 1
  let S := lost A d m (k+1)
  have h : F.ker ≤ S := step_in_loss A d m k
  have a := (F.ker.addSubgroupOf S).index_mul_card
  rw [show (F.ker.addSubgroupOf S).index = Nat.card (lost A d m k) from
    (AddSubgroup.relIndex_ker S F).trans (congrArg (fun L : AddSubgroup ((V) (m+k)) =>
      Nat.card L) (loss_restrict A d m k)),
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv,
    show F.ker = lost A d (m+k) 1 from exact_loss A d _ _] at a
  exact a.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
