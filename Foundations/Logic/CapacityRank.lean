import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Module.Submodule.Basic

/-! Exact coordinate projections for the ATG capacity and finite survival proofs. -/
namespace Foundations.Logic.CapacityRank
noncomputable section
open scoped Classical
variable {ι K : Type*} [Field K]

variable (K) in
def space (s : Set ι) : Submodule K (ι → K) where
  carrier := {x | ∀ i, i ∉ s → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hx hy i hi => by rw [Pi.add_apply,hx i hi,hy i hi,zero_add]
  smul_mem' := fun c _ hx i hi => by rw [Pi.smul_apply,hx i hi,smul_zero]

theorem space_le {s t : Set ι} : space K s ≤ space K t ↔ s ⊆ t := by
  constructor
  · intro le i hi
    by_contra out
    let e : ι → K := Pi.single i 1
    have mem : e ∈ space K s := fun j hj =>
      Pi.single_eq_of_ne (show j ≠ i from fun eq => hj (eq.symm ▸ hi)) _
    have z : e i = 0 := le mem i out
    rw [show e i = 1 by simp only [e,Pi.single_eq_same]] at z
    exact one_ne_zero z
  exact fun sub _ h i hi => h i (fun mem => hi (sub mem))

/-- The diagonal projection onto the occupied coordinates. Its entries
are natural numbers so its trace can be minimized without a cast. -/
def projector (s : Set ι) : Matrix ι ι ℕ :=
  Matrix.diagonal fun i => if i ∈ s then 1 else 0

variable [Fintype ι]

theorem absorb {s t : Set ι} (sub : s ⊆ t) :
    projector s * projector t = projector s := by
  rw [projector,projector,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  by_cases h : i ∈ s
  · simp only [if_pos h,if_pos (sub h),one_mul]
  simp only [if_neg h,zero_mul]

def rank (s : Set ι) := (projector s).trace

theorem rank_mono {s t : Set ι} (sub : s ⊆ t) : rank s ≤ rank t := by
  rw [rank,rank,projector,projector,Matrix.trace_diagonal,Matrix.trace_diagonal]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases h : i ∈ s
  · rw [if_pos h,if_pos (sub h)]
  rw [if_neg h]
  exact Nat.zero_le _

theorem eq_of_rank {s t : Set ι} (sub : s ⊆ t) (back : rank t ≤ rank s) : s = t := by
  apply Set.Subset.antisymm sub
  intro i hi
  by_contra out
  apply back.not_gt
  rw [rank,rank,projector,projector,Matrix.trace_diagonal,Matrix.trace_diagonal]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · by_cases h : j ∈ s
    · rw [if_pos h,if_pos (sub h)]
    rw [if_neg h]
    exact Nat.zero_le _
  rw [if_neg out,if_pos hi]
  exact zero_lt_one

theorem stabilize (A : ℕ → Set ι) (desc : Antitone A) : ∃ n, ∀ m ≥ n, A m = A n := by
  have ex : ∃ r, ∃ n, rank (A n) = r := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec ex
  exact ⟨n,fun m le => eq_of_rank (desc le) (hn.trans_le (Nat.find_min' ex ⟨m,rfl⟩))⟩

/-- A positive test removes its coordinate from the common nullspace. -/
theorem uniform_cut (P : ℕ → ι → Prop)
    (keep : ∀ {n m}, n ≤ m → ∀ i, P n i → P m i) :
    ∃ n, ∀ m ≥ n, ∀ i, (∃ k, P k i) → P m i := by
  let A := fun n => {i | ¬ P n i}
  have desc : Antitone A := fun _ _ le i neg ok => neg (keep le i ok)
  obtain ⟨n,fixed⟩ := stabilize A desc
  refine ⟨n,fun m hm i hit => ?_⟩
  obtain ⟨k,hk⟩ := hit
  have sub : A m ⊆ A (max m k) :=
    ((fixed m hm).trans (fixed (max m k) (hm.trans (le_max_left m k))).symm).le
  exact Classical.byContradiction fun miss =>
    (show ¬ P (max m k) i from sub (a := i) miss) (keep (le_max_right m k) i hk)

#print axioms stabilize
#print axioms uniform_cut
end
end Foundations.Logic.CapacityRank
