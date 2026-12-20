/- Ravel Project, various models
A single compatible Tate thread across arbitrary changing windows. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SlowCut
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "W" => eventualKernel A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (x : Index → Integral A p)
def strand (k : ℕ) : Quad A := fun a => (x a).val k

omit [Fact p.Prime] in
theorem strand_drop (i k : ℕ) : p^i • strand A x (k+i) = strand A x k :=
  funext fun a => Tate.drop (x a) i k

omit [Fact p.Prime] in
theorem strand_kill (k : ℕ) : p^k • strand A x k = 0 :=
  funext fun a => Tate.torsion (x a) k

def movingPoint (m k : ℕ) : fullCut A d m k :=
  ⟨(Q) m (strand A x k), show p^k • (Q) m (strand A x k) = 0 by
    rw [← map_nsmul,strand_kill,map_zero]⟩

theorem moving_back (m k j : ℕ) :
    backRead A d m j (movingPoint A d x (m+j) (k+j)).val =
      (movingPoint A d x m k).val := by
  change backRead A d m j ((Q) (m+j) (strand A x (k+j))) = _
  rw [back_read,strand_drop]
  rfl

open scoped Classical in
def exposed (k : ℕ) : ℝ := if strand A x k ∈ (W) then 0 else 1

theorem moving_read (m k : ℕ) (le : M+k ≤ m) (i : ℕ) (hi : i ≤ k) :
    visible A d hm m k le (movingPoint A d x m k) i = exposed A d x (k-i) := by
  have z := (transport_kernel A d hm m k le (movingPoint A d x m k)).mpr
    ⟨_,strand_kill A x k,rfl⟩
  have h : visible A d hm m k le (movingPoint A d x m k) i = 0 ↔
      strand A x (k-i) ∈ (W) := by
    rw [visible_drop,z,sub_zero,Subtype.ext_iff]
    change p^i • (Q) m (strand A x k) = 0 ↔ _
    have e := strand_drop A x i (k-i)
    rw [Nat.sub_add_cancel hi] at e
    rw [← map_nsmul,e,project_zero]
    exact ⟨fun t => ⟨_,t⟩, fun t => kernel_mono A d.basis (H)
      (by omega : M+(k-i) ≤ m) (enter_all A d M hm _ _ (strand_kill A x _) t)⟩
  unfold exposed
  split
  · exact h.mpr (by assumption)
  · rename_i miss
    have nz := mt h.mp miss
    unfold visible at nz ⊢
    split <;> simp_all

def movingArea (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
    (x : Index → Integral A p) (k : ℕ) :=
  firstMoment (visible A d hm (M+k) k le_rfl (movingPoint A d x (M+k) k)) k

theorem moving_sum (m k : ℕ) (le : M+k ≤ m) :
    firstMoment (visible A d hm m k le (movingPoint A d x m k)) k =
      ∑ i ∈ Finset.range k, exposed A d x (k-i) := by
  rw [moment_area]
  exact Finset.sum_congr rfl fun i hi => moving_read A d hm x m k le i (Finset.mem_range.mp hi).le

theorem moving_step (k : ℕ) :
    movingArea A d hm x (k+1) = exposed A d x (k+1) + movingArea A d hm x k := by
  unfold movingArea
  rw [moving_sum,moving_sum,Finset.sum_range_succ',Nat.sub_zero,add_comm]
  simp

theorem moving_full (miss : strand A x 1 ∉ (W)) (k : ℕ) :
    movingArea A d hm x k = k := by
  induction k with
  | zero => simp [movingArea,firstMoment]
  | succ k ih =>
    have t : strand A x (k+1) ∉ (W) := by
      intro h
      apply miss
      have e := strand_drop A x k 1
      rw [add_comm 1] at e
      rw [← e]
      exact (W).nsmul_mem h _
    rw [moving_step,ih,exposed,if_neg t]
    push_cast
    ring

theorem moving_witness (bad : ¬ uniformFrames A d.basis) :
    ∃ y : Index → Integral A p, ∀ k : ℕ, movingArea A d hm y k = k := by
  obtain ⟨i,j,nz⟩ := (persistent_iff A d).mp bad
  obtain ⟨X,hX⟩ := killed_tuple A d _ (axial_killed A d i j)
  let y (a : Index) := Tate.synth d.basis (X a)
  refine ⟨y,moving_full A d hm y ?_⟩
  rw [show strand A y 1 = axial A d i j from hX]
  rintro ⟨n,h⟩
  apply nz n
  change axial A d i j ∈ (pointProjection A d (H) n).ker
  rwa [exact_kernel]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
