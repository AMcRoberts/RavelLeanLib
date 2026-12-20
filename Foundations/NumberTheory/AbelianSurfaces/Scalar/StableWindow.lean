/- Ravel Project, various models
One maximal first layer controls all deeper windows, even when the
union of the kernels misses some of the torsion. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticGrowth
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CommonReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti CategoryTheory AlgebraicGeometry Spin
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "T" => torsionQuad (p := p) A 1
local notation "Y" => principalOrbit A d

def eventualKernel : AddSubgroup (Quad A) where
  carrier := {x | ∃ n, x ∈ (K) n}
  zero_mem' := ⟨0, ((K) 0).zero_mem⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨m+n, ((K) (m+n)).add_mem
      (kernel_mono A d.basis (H) (Nat.le_add_right m n) hx)
      (kernel_mono A d.basis (H) (Nat.le_add_left n m) hy)⟩
  neg_mem' := by
    rintro x ⟨n,h⟩
    exact ⟨n, ((K) n).neg_mem h⟩

def stableRead := QuotientAddGroup.mk' (eventualKernel A d)

theorem enter_first (M : ℕ) (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (x : Quad A) (hx : p • x = 0) (he : x ∈ eventualKernel A d) :
    x ∈ (K) M := by
  obtain ⟨n,hn⟩ := he
  have a : x ∈ absorbed A d (M+n) :=
    ⟨kernel_mono A d.basis (H) (by omega : n ≤ M+n) hn,
      show p^1 • x = 0 by rwa [pow_one]⟩
  rw [hm _ (by omega)] at a
  exact a.1

theorem enter_all (M : ℕ) (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (k : ℕ) (x : Quad A) (hx : p^k • x = 0) (he : x ∈ eventualKernel A d) :
    x ∈ (K) (M+k) := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero,one_smul] at hx
    rw [hx]
    exact AddSubgroup.zero_mem _
  | succ k ih =>
    have z : p^k • (p • x) = 0 := by rw [← mul_smul,← pow_succ,hx]
    obtain ⟨y,hy,ey⟩ := (kernel_drop A d (M+k) _).mp
      (ih (p • x) z ((eventualKernel A d).nsmul_mem he p))
    have hxy := enter_first A d M hm (x-y)
      (by rw [smul_sub,ey,sub_self]) ((eventualKernel A d).sub_mem he ⟨_,hy⟩)
    have t := ((K) (M+k+1)).add_mem (kernel_mono A d.basis (H)
      (by omega : M ≤ M+k+1) hxy) hy
    rw [sub_add_cancel] at t
    exact t

def stableLayer (k : ℕ) := (torsionQuad (p := p) A k).map (stableRead A d)

theorem stable_card (M : ℕ) (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (m : ℕ) (le : M ≤ m) (k : ℕ) :
    Nat.card (stableLayer A d k) = lossCount A d m k := by
  unfold stableLayer lossCount lost
  rw [← AddSubgroup.relIndex_ker,← AddSubgroup.relIndex_ker]
  have hk : (stableRead A d).ker = eventualKernel A d := QuotientAddGroup.ker_mk' _
  have hq : ((Q) (m+k)).ker = (K) (m+k) := by
    ext x; exact project_zero A d.basis (H) _ _
  rw [hk,hq,← AddSubgroup.inf_relIndex_right,← AddSubgroup.inf_relIndex_right ((K) (m+k))]
  congr 1
  ext x
  exact ⟨fun h => ⟨kernel_mono A d.basis (H) (Nat.add_le_add_right le k)
    (enter_all A d M hm k x h.2 h.1),h.2⟩,fun h => ⟨⟨_,h.1⟩,h.2⟩⟩

theorem stable_growth :
    ∃ r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧
      ∀ k, Nat.card (stableLayer A d k) = p^(r*k) := by
  obtain ⟨M,hm⟩ := largest_absorbed A d
  obtain ⟨N,r,hr,c⟩ := exact_growth A d
  exact ⟨r,hr,fun k => (stable_card A d M hm (M+N) (by omega) k).trans (c _ (by omega) k)⟩

theorem finite_width_iff :
    (∃ B : ℕ, ∀ k, Nat.card (stableLayer A d k) ≤ B) ↔ uniformFrames A d.basis := by
  obtain ⟨r,hr,c⟩ := stable_growth A d
  rw [← hr]
  constructor
  · rintro ⟨B,hB⟩
    by_contra ne
    have t := hB B
    rw [c] at t
    exact (B.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (Fact.out : p.Prime).two_le B).trans
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_mul_of_pos_left B (Nat.pos_of_ne_zero ne))))).not_ge t
  · intro e
    exact ⟨1,fun k => by rw [c,e,zero_mul,pow_zero]⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
