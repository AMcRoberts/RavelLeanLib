/- Ravel Project, various models
The arithmetic first moment on arbitrary lifts of the sixteen axial
probes. Use the same collar cancellation theorem as NoRealTrap. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CutMoment
import Foundations.Spectral.UnifiedCarrierGap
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
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
open Foundations.Spectral.UnifiedCarrierGap

open scoped Classical in
def axialMode (s : Index × Index) : ℝ :=
  if axial A d s.1 s.2 ∈ (W) then 0 else 1

theorem axial_zero : axialMode A d = 0 ↔ uniformFrames A d.basis := by
  rw [axial_iff]
  constructor
  · intro h i j
    have z := congrFun h (i,j)
    by_contra miss
    have a : axial A d i j ∉ (W) := miss
    simp [axialMode,a] at z
  · intro h
    funext s
    have a : axial A d s.1 s.2 ∈ (W) := h _ _
    simp [axialMode,a]

variable (s : Index × Index) (k : ℕ)
local notation "n" => (k+1)
local notation "m" => (M+(k+1))
local notation "b" => visible A d hm (m) (n) le_rfl

theorem axial_area (v : Quad A) (hv : p^k • v = axial A d s.1 s.2)
    (x : (C) (m) (n)) (e : (Q) (m) v = x.val) :
    |axialMode A d s| * ((k : ℝ)+1) ≤ firstMoment ((b) x) (n) := by
  unfold axialMode
  split
  · rw [abs_zero,zero_mul,moment_area]
    exact Finset.sum_nonneg fun i _ => by unfold visible; split <;> norm_num
  · rename_i miss
    have a : p^(k+1) • v = 0 := by rw [pow_succ',mul_smul,hv,axial_killed]
    have z := (transport_kernel A d hm (m) (n) le_rfl x).mpr ⟨v,a,e⟩
    have live (i : ℕ) (hi : i < k+1) : p^i • x ≠ 0 := by
      intro t
      have h : p^k • x = 0 := by
        have w := congrArg (fun a : (C) (m) (n) => p^(k-i) • a) t
        change p^(k-i) • (p^i • x) = p^(k-i) • (0 : (C) (m) (n)) at w
        rw [← mul_smul,← pow_add,Nat.sub_add_cancel (by omega : i ≤ k),smul_zero] at w
        exact w
      have y : p^k • x.val = 0 := congrArg Subtype.val h
      rw [← e,← map_nsmul,hv,project_zero] at y
      exact miss ⟨_,y⟩
    rw [moment_from_full_order A d hm (m) (n) le_rfl x z live]
    simp

theorem axial_attained :
    ∃ v : Quad A, p^k • v = axial A d s.1 s.2 ∧
      ∃ x : (C) (m) (n), (Q) (m) v = x.val ∧
        firstMoment ((b) x) (n) = |axialMode A d s| * ((k : ℝ)+1) := by
  by_cases h : axial A d s.1 s.2 ∈ (W)
  · have first := enter_first A d M hm _ (axial_killed A d s.1 s.2) h
    obtain ⟨v,hv,e⟩ := (depth_drop A d M k _).mp first
    refine ⟨v,e,0,(project_zero A d.basis (H) _ _).mpr
      (kernel_mono A d.basis (H) (by omega : M+k ≤ M+(k+1)) hv),?_⟩
    rw [moment_area]
    simp [axialMode,h,visible]
  · obtain ⟨X,hX⟩ := killed_tuple A d _ (axial_killed A d s.1 s.2)
    let v := matrixPoints A d.basis (k+1) X
    have hv : p^k • v = axial A d s.1 s.2 := by
      rw [← hX]
      funext r
      have z := Tate.drop (Tate.synth d.basis (X r)) k 1
      rw [add_comm 1] at z
      exact z
    have a : p^(k+1) • v = 0 := by rw [pow_succ',mul_smul,hv,axial_killed]
    let x : (C) (m) (n) := ⟨(Q) (m) v,show p^(k+1) • (Q) (m) v = 0 by
      rw [← map_nsmul,a,map_zero]⟩
    refine ⟨v,hv,x,rfl,le_antisymm ?_ (axial_area A d hm s k v hv x rfl)⟩
    rw [moment_area]
    have cap : (∑ i ∈ Finset.range (k+1), (b) x i) ≤
        ∑ _i ∈ Finset.range (k+1), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => by unfold visible; split <;> norm_num
    simpa [axialMode,h] using cap

theorem axial_collar :
    (∀ a : Index × Index, ∃ B : ℝ, ∀ q : ℝ, ∃ w : ℕ, q ≤ (w:ℝ)+1 ∧
      ∃ v : Quad A, p^w • v = axial A d a.1 a.2 ∧
        ∃ x : (C) (M+(w+1)) (w+1), (Q) (M+(w+1)) v = x.val ∧
          firstMoment (visible A d hm _ _ le_rfl x) (w+1) ≤ B) ↔ uniformFrames A d.basis := by
  rw [← axial_zero]
  constructor
  · intro c
    apply faithful_vanish_of_collar (fun i (f : Index × Index → ℝ) => f i)
      (fun _ z => funext z)
    intro a
    obtain ⟨B,h⟩ := c a
    refine ⟨0,B,fun q => ?_⟩
    obtain ⟨w,t,v,hv,x,e,l⟩ := h q
    exact ⟨(w:ℝ)+1,by simpa using t,by rw [sub_zero]; exact (axial_area A d hm a w v hv x e).trans l⟩
  · intro z a
    refine ⟨0,fun q => ?_⟩
    obtain ⟨w,t⟩ := exists_nat_gt q
    obtain ⟨v,hv,x,e,l⟩ := axial_attained A d hm a w
    exact ⟨w,by linarith,v,hv,x,e,by rw [l,z]; simp⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
