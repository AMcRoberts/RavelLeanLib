/- Ravel Project, various models
Endpoint cancellation and its first moment on a matched arithmetic cut. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CutTransport
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section

def edgeChange (b : ℕ → ℝ) (i : ℕ) := b i - b (i+1)
def firstMoment (b : ℕ → ℝ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, ((i : ℝ)+1) * edgeChange b i

theorem endpoint_sum (b : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, edgeChange b i = b 0 - b k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih,edgeChange]; ring

theorem moment_tel (b : ℕ → ℝ) (k : ℕ) :
    firstMoment b k = (∑ i ∈ Finset.range k, b i) - k * b k := by
  unfold firstMoment
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ,edgeChange]
    push_cast
    ring

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)
local notation "Q" => projectOrbit A d.basis (H)
local notation "V" => orbitQuotient A d.basis (H)
local notation "W" => eventualKernel A d
local notation "C" => fullCut A d
variable {M : ℕ} (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M)
variable (m k : ℕ) (le : M+k ≤ m)

open scoped Classical in
def visible (hm : ∀ n ≥ M, absorbed A d n = absorbed A d M) (m k : ℕ) (le : M+k ≤ m)
    (x : (C) m k) (i : ℕ) : ℝ :=
  if cutTransport A d hm m k le i x = cutTransport A d hm m k le k x then 0 else 1

local notation "T" => cutTransport A d hm m k le
local notation "B" => visible A d hm m k le

theorem visible_end (x : (C) m k) : (B) x k = 0 := by simp [visible]

theorem endpoint_cap (x : (C) m k) :
    |∑ i ∈ Finset.range k, edgeChange ((B) x) i| ≤ 1 := by
  rw [endpoint_sum,visible_end,sub_zero,visible]
  split <;> norm_num

theorem visible_drop (x : (C) m k) (i : ℕ) :
    (B) x i = 0 ↔ p^i • (x - (T) k x) = 0 := by
  rw [visible,transport_split A d hm m k le i x]
  simp

theorem moment_area (x : (C) m k) :
    firstMoment ((B) x) k = ∑ i ∈ Finset.range k, (B) x i := by
  rw [moment_tel,visible_end,mul_zero,sub_zero]

theorem moment_from_full_order (x : (C) m k) (hx : (T) k x = 0)
    (survives : ∀ i < k, p^i • x ≠ 0) : firstMoment ((B) x) k = k := by
  rw [moment_area]
  have b : ∀ i ∈ Finset.range k, (B) x i = 1 := by
    intro i hi
    have z := survives i (Finset.mem_range.mp hi)
    rw [visible,transport_split A d hm m k le i x,hx,sub_zero,zero_add,if_neg z]
  rw [Finset.sum_congr rfl b]
  simp

theorem longest_cut (bad : ¬ uniformFrames A d.basis) :
    ∃ x : (C) m k, firstMoment ((B) x) k = k := by
  obtain ⟨i,j,nz⟩ := (persistent_iff A d).mp bad
  obtain ⟨X,hX⟩ := killed_tuple A d _ (axial_killed A d i j)
  let v := matrixPoints A d.basis k X
  have kill : p^k • v = 0 := funext fun r => Tate.torsion (Tate.synth d.basis (X r)) k
  let x : (C) m k := ⟨(Q) m v,show p^k • (Q) m v = 0 by rw [← map_nsmul,kill,map_zero]⟩
  refine ⟨x,moment_from_full_order A d hm m k le x
    ((transport_kernel A d hm m k le x).mpr ⟨v,kill,rfl⟩) ?_⟩
  intro t ht z
  have e : p^(k-1) • v = axial A d i j := by
    rw [← hX]
    funext r
    have s := Tate.drop (Tate.synth d.basis (X r)) (k-1) 1
    rw [show 1+(k-1) = k by omega] at s
    exact s
  have u : p^(k-1) • x = 0 := by
    rw [← Nat.sub_add_cancel (by omega : t ≤ k-1),pow_add,mul_smul,z,smul_zero]
  have a : p^(k-1) • (Q) m v = 0 := congrArg Subtype.val u
  rw [← map_nsmul,e,project_zero] at a
  apply nz m
  change axial A d i j ∈ (pointProjection A d (H) m).ker
  rwa [exact_kernel]

theorem returning_cut (good : uniformFrames A d.basis) (x : (C) m k) :
    firstMoment ((B) x) k = 0 := by
  obtain ⟨u,hu,v,hv,e⟩ := (full_cut_rep A d _ _ _).mp x.property
  obtain ⟨N,hN⟩ := bounded_delay A d good
  have mem : v ∈ (pointProjection A d (H) (N+k)).ker := hN k _ le_rfl v hv
  rw [exact_kernel] at mem
  have t := (project_zero A d.basis (H) m v).mpr
    (kernel_mono A d.basis (H) le (enter_all A d M hm k v hv ⟨_,mem⟩))
  have fixed : (T) k x = x := by
    apply Subtype.ext
    rw [transport_value A d hm m k le k x hu hv e,hv,add_zero,← e,map_add,t,add_zero]
  rw [moment_area]
  exact Finset.sum_eq_zero fun i _ => (visible_drop A d hm m k le x i).mpr
    (by rw [fixed,sub_self,smul_zero])
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
