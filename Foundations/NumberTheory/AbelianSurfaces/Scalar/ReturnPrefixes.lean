/- Ravel Project, various models
Recover literal occurrence indices from both signs in the same child
coefficient. The difference of their prefixes determines the ancestor
displacement uniquely over the integers. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedChainTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.UnmatchedDecay
open PisotSpec.NoRealTrap PisotSpec.OrderedResidueSupport Matrix
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n : ℕ} (sigma : Subst n)
local notation "Pos" => Fin n → ℤ

theorem contribution_index (X : Fin n → Lau n) (k : ℕ) (i : Fin n) (v : Pos)
    (c : Fin n) (w : Pos) (nz : contribution sigma X k i v c w ≠ 0) :
    ∃ r : Fin (sigma.iter k i).length, (sigma.iter k i)[r] = c ∧
      (sigma.mat^k) *ᵥ v + cut (sigma.iter k i) r = w := by
  classical
  let u := sigma.iter k i
  let D := (sigma.mat^k) *ᵥ v
  have h : co (c,w) (chain u D) ≠ 0 := by
    intro e
    exact nz (mul_eq_zero_of_right _ e)
  rw [chain_sum,co_sum] at h
  obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have eq : (u[r],D + cut u r) = (c,w) := by
    by_contra ne
    rw [co_tl,if_neg ne] at hr
    exact hr rfl
  exact ⟨r,Prod.mk.inj eq⟩

theorem prefix_recovery (det : sigma.mat.det ≠ 0) (k : ℕ)
    (v u l r : Pos) (e : (sigma.mat^k) *ᵥ v + l = (sigma.mat^k) *ᵥ u + r) :
    ∀ z : Pos, (sigma.mat^k) *ᵥ z = r-l ↔ z = v-u := by
  have base : (sigma.mat^k) *ᵥ (v-u) = r-l := by
    rw [mulVec_sub,sub_eq_sub_iff_add_eq_add,add_comm r]
    exact e
  intro z
  rw [← base]
  constructor
  · intro q
    apply sub_eq_zero.mp
    exact Matrix.eq_zero_of_mulVec_eq_zero
      (show (sigma.mat^k).det ≠ 0 by rw [det_pow]; exact pow_ne_zero k det)
      (by rw [mulVec_sub,q,sub_self])
  · exact fun q => congrArg _ q

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)

theorem signed_prefix_collision (det : sigma.mat.det ≠ 0) (b : Fin n)
    (y : List (Fin n)) (X : Fin n → Lau n) (x : Index → Integral A p) (t m k : ℕ)
    (h : oppositeTags sigma X k (returnPhase b y ((Q) m (strand A x t)))) :
    ∃ (c : Fin n) (w : Pos) (i : Fin n) (v : Pos) (j : Fin n) (u : Pos)
      (r : Fin (sigma.iter k i).length) (s : Fin (sigma.iter k j).length),
      0 < contribution sigma X k i v c w ∧ contribution sigma X k j u c w < 0 ∧
      (sigma.iter k i)[r] = c ∧ (sigma.iter k j)[s] = c ∧
      (sigma.mat^k) *ᵥ v + cut (sigma.iter k i) r = w ∧
      (sigma.mat^k) *ᵥ u + cut (sigma.iter k j) s = w ∧
      (∀ z : Pos, (sigma.mat^k) *ᵥ z =
        cut (sigma.iter k j) s - cut (sigma.iter k i) r ↔ z = v-u) ∧
      ∀ q : ℕ, backRead A d m q
        ((v b - u b) • (Q) (m+q) (strand A x (t+q))) ≠ 0 := by
  obtain ⟨c,w,i,v,j,u,hi,hj,nz⟩ := arithmetic_collision sigma b A d y X x t m k h
  obtain ⟨r,hr,er⟩ := contribution_index sigma X k i v c w hi.ne'
  obtain ⟨s,hs,es⟩ := contribution_index sigma X k j u c w hj.ne
  exact ⟨c,w,i,v,j,u,r,s,hi,hj,hr,hs,er,es,
    prefix_recovery sigma det k v u _ _ (er.trans es.symm),nz⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
