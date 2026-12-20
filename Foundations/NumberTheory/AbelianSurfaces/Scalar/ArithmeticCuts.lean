/- Ravel Project, various models
Matched cuts on full torsion windows of the arithmetic quotients. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimeBalance
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "V" => orbitQuotient A d.basis (H)
local notation "W" => eventualKernel A d

def fullCut (m k : ℕ) : AddSubgroup ((V) m) :=
  (p^k • AddMonoidHom.id ((V) m) : (V) m →+ (V) m).ker

theorem full_cut_rep (m k : ℕ) (x : (V) m) :
    x ∈ fullCut A d m k ↔ ∃ u ∈ (K) (m+k), ∃ v : Quad A, p^k • v = 0 ∧ (Q) m (u+v) = x := by
  change p^k • x = 0 ↔ _
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective ((K) m) x
    change p^k • (Q) m y = 0 at h
    rw [← map_nsmul,project_zero,depth_drop A d m k] at h
    obtain ⟨u,hu,e⟩ := h
    exact ⟨u,hu,y-u,by rw [smul_sub,e,sub_self],by rw [add_sub_cancel]; rfl⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    rw [← map_nsmul,smul_add,hv,add_zero,project_zero,depth_drop A d m k]
    exact ⟨u,hu,rfl⟩

variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
include hm

theorem pull_inside (m j : ℕ) (le : M ≤ m) (u : Quad A) (hu : u ∈ (W)) :
    p^j • u ∈ (K) m ↔ u ∈ (K) (m+j) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_comm (p^j), mul_smul]
    constructor
    · intro t
      obtain ⟨v,hv,e⟩ := (kernel_drop A d m _).mp t
      have a := enter_first A d M hm (p^j • u-v) (by rw [smul_sub,e,sub_self])
        ((W).sub_mem ((W).nsmul_mem hu _) ⟨_,hv⟩)
      have b := ((K) (m+1)).add_mem (kernel_mono A d.basis (H) (by omega : M ≤ m+1) a) hv
      rw [sub_add_cancel] at b
      rw [show m+j.succ = m+1+j by omega]
      exact (ih (m+1) (by omega)).mp b
    · intro t
      rw [show m+j.succ = m+1+j by omega] at t
      exact (kernel_drop A d m _).mpr ⟨_,(ih (m+1) (by omega)).mpr t,rfl⟩

theorem cut_separates (m k : ℕ) (le : M+k ≤ m) (u v : Quad A)
    (hu : u ∈ (W)) (hv : p^k • v = 0) :
    (Q) m (u+v) = 0 ↔ u ∈ (K) m ∧ v ∈ (K) m := by
  rw [project_zero]
  constructor
  · intro t
    have a : v ∈ (W) := by
      simpa using (W).sub_mem (show u+v ∈ (W) from ⟨m,t⟩) hu
    have b := kernel_mono A d.basis (H) le (enter_all A d M hm k v hv a)
    exact ⟨by simpa using ((K) m).sub_mem t b,b⟩
  · exact fun h => ((K) m).add_mem h.1 h.2

theorem cut_match (m j k : ℕ) (le : M+k ≤ m) (u v : Quad A)
    (hu : u ∈ (W)) (hv : p^k • v = 0) :
    (Q) (m+j) (u+v) = 0 ↔ (Q) m (p^j • u+v) = 0 := by
  rw [cut_separates A d hm (m+j) k (by omega) u v hu hv,
    cut_separates A d hm m k le _ v ((W).nsmul_mem hu _) hv,
    pull_inside A d hm m j (by omega) u hu]
  constructor
  · exact fun h => ⟨h.1,kernel_mono A d.basis (H) le
      (enter_all A d M hm k v hv ⟨_,h.2⟩)⟩
  · exact fun h => ⟨h.1,kernel_mono A d.basis (H) (Nat.le_add_right m j) h.2⟩

theorem cut_agree (m j k : ℕ) (le : M+k ≤ m) {u v a b : Quad A}
    (hu : u ∈ (W)) (hv : p^k • v = 0) (ha : a ∈ (W)) (hb : p^k • b = 0) :
    (Q) (m+j) (u+v) = (Q) (m+j) (a+b) ↔ (Q) m (p^j • u+v) = (Q) m (p^j • a+b) := by
  have t := cut_match A d hm m j k le (u-a) (v-b) ((W).sub_mem hu ha)
    (by rw [smul_sub,hv,hb,sub_self])
  rw [smul_sub,show u-a+(v-b) = u+v-(a+b) by abel,
    show p^j • u-p^j • a+(v-b) = p^j • u+v-(p^j • a+b) by abel,
    map_sub,map_sub,sub_eq_zero,sub_eq_zero] at t
  exact t
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
