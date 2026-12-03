import Foundations.Substitutions.Model.PacketEscape
import Mathlib.Analysis.Matrix.PosDef

/-! Real spectral interpretation of the exact finite neutral Hamiltonian.
The empty NC sector is excluded from the lowest-eigenvalue definition. -/
namespace Foundations.Substitutions.Model

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

noncomputable def leastEigenvalue (A : Matrix V V ℝ) (hermitian : A.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hermitian.eigenvalues

theorem leastEigenvalue_pos_iff (A : Matrix V V ℝ) (hermitian : A.IsHermitian) :
    0 < leastEigenvalue A hermitian ↔ A.PosDef := by
  rw [hermitian.posDef_iff_eigenvalues_pos]
  exact (Finset.lt_inf'_iff Finset.univ_nonempty).trans (by simp)

/-- Exact determinant/tracial lower bound for a positive semidefinite
finite Hamiltonian. The added one keeps the denominator positive. -/
theorem leastEigenvalue_det_trace_bound (A : Matrix V V ℝ) (positive : A.PosSemidef) :
    A.det/(1+A.trace)^(Fintype.card V-1) ≤ leastEigenvalue A positive.isHermitian := by
  classical
  let eig := positive.isHermitian.eigenvalues
  obtain ⟨i,_,minimum⟩ := Finset.exists_min_image Finset.univ eig Finset.univ_nonempty
  have minEq : leastEigenvalue A positive.isHermitian=eig i := by
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ i)
    · apply Finset.le_inf'
      intro j hj
      exact minimum j hj
  have nonnegative (j : V) : 0≤eig j := positive.eigenvalues_nonneg j
  have trace : A.trace=∑ j, eig j := by simpa [eig] using positive.isHermitian.trace_eq_sum_eigenvalues
  have traceNonneg : 0≤A.trace := by rw [trace]; exact Finset.sum_nonneg (fun j _ => nonnegative j)
  have upper (j : V) : eig j≤1+A.trace := by
    have h : eig j≤∑ k, eig k := Finset.single_le_sum (fun k _ => nonnegative k) (Finset.mem_univ j)
    rw [← trace] at h
    linarith
  have productBound : (∏ j∈Finset.univ.erase i, eig j)≤
      (1+A.trace)^(Fintype.card V-1) := by
    calc
      _ ≤ ∏ _j∈Finset.univ.erase i, (1+A.trace) :=
        Finset.prod_le_prod (fun j _ => nonnegative j) (fun j _ => upper j)
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
  have det : A.det=eig i*(∏ j∈Finset.univ.erase i, eig j) := by
    rw [positive.isHermitian.det_eq_prod_eigenvalues]
    exact (Finset.mul_prod_erase Finset.univ eig (Finset.mem_univ i)).symm
  have denominator : 0 < (1+A.trace)^(Fintype.card V-1) := by positivity
  apply (div_le_iff₀ denominator).mpr
  rw [det,minEq]
  exact mul_le_mul_of_nonneg_left productBound (nonnegative i)

namespace CompletePacket

variable {Label Node : Type*} [DecidableEq Label] [Fintype Node] [DecidableEq Node]
    (C : CompletePacket Label Node ℝ) [Nonempty C.NC]

noncomputable def neutralGroundEnergy : ℝ :=
  leastEigenvalue C.neutralH
    (neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val) C.ncCountMatrix).isHermitian

theorem neutral_ground_positive_iff_access :
    0<C.neutralGroundEnergy ↔ ∀ i : C.NC, C.ReachesCoincidence i := by
  rw [neutralGroundEnergy,leastEigenvalue_pos_iff,C.neutral_posDef_iff_all_reach]

theorem neutral_ground_det_trace_bound :
    C.neutralH.det/(1+C.neutralH.trace)^(Fintype.card C.NC-1) ≤ C.neutralGroundEnergy :=
  leastEigenvalue_det_trace_bound C.neutralH
    (neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val) C.ncCountMatrix)

end CompletePacket
end Foundations.Substitutions.Model
