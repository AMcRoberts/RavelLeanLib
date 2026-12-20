/- Ravel Project, various models
Finite-dimensional field descent for the old-level return.
References in docs/ScalarReturn.md. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Support
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Determining

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section

/-- A nonzero joint kernel vector over a field extension descends.
Only the source has finite dimension. The test family is unbounded. -/
theorem descend_field {k K J H : Type} [Field k] [Field K] [Fintype J]
    (φ : k →+* K) (rows : H → J → k) (v : J → K)
    (nz : v ≠ 0) (van : ∀ i, readRow φ (rows i) v = 0) :
    ∃ z : J → k, z ≠ 0 ∧ ∀ i, rows i ⬝ᵥ z = 0 := by
  classical
  obtain ⟨s,sub,span⟩ := finite_tests (R:=k) (Set.range rows)
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! eq
    exact nz (funext eq)
  let q : Unit → J → k := fun _ => Pi.single j 1
  have pt : ∀ d : k, d ≠ 0 → ∃ (ψ : k →+* K) (x : J → K) (b : Unit),
      ψ d ≠ 0 ∧ (∀ a : s, readRow ψ a.val x = 0) ∧ readRow ψ (q b) x ≠ 0 := by
    intro d nd
    refine ⟨φ,v,(),(map_ne_zero_iff φ φ.injective).mpr nd,?_,?_⟩
    · intro a
      obtain ⟨i,hi⟩ := sub a.property
      rw [← hi,van]
    · have e : (φ ∘ q ()) = Pi.single j 1 := by
        funext i
        by_cases same : i = j
        · subst i; simp [q]
        · simp [q,same]
      rw [readRow,e,single_dotProduct,one_mul]
      exact hj
  obtain ⟨z,b,ker,vis⟩ := lift_kernel (fun a : s => a.val) q pt
  refine ⟨z,fun h => vis (by rw [h,dotProduct_zero]),fun i => ?_⟩
  obtain ⟨c,h⟩ := span (rows i) ⟨i,rfl⟩
  rw [← h]
  have sum : (∑ a : s, c a • a.val) ⬝ᵥ z = ∑ a : s, c a * (a.val ⬝ᵥ z) := by
    simp only [dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
  rw [sum]
  exact Finset.sum_eq_zero fun a _ => by rw [ker a,mul_zero]

/-- Apply the joint kernel theorem to a prescribed family of Hecke
operators, with arbitrary index type, at a finite level. -/
theorem descend_eigen {k K J H : Type} [Field k] [Field K] [Fintype J] [DecidableEq J]
    (φ : k →+* K) (T : H → Matrix J J k) (χ : H → k)
    (v : J → K) (nz : v ≠ 0)
    (eig : ∀ h, (T h).map φ *ᵥ v = φ (χ h) • v) :
    ∃ z : J → k, z ≠ 0 ∧ ∀ h, T h *ᵥ z = χ h • z := by
  let rows := fun p : H × J => T p.1 p.2 - Pi.single p.2 (χ p.1)
  have van (p : H × J) : readRow φ (rows p) v = 0 := by
    have sub : φ ∘ rows p = (T p.1).map φ p.2 - Pi.single p.2 (φ (χ p.1)) := by
      funext j
      by_cases same : j = p.2
      · subst j; simp [rows]
      · simp [rows,same]
    rw [readRow,sub,sub_dotProduct,single_dotProduct,sub_eq_zero]
    exact congrFun (eig p.1) p.2
  obtain ⟨z,ne,hz⟩ := descend_field φ rows v nz van
  refine ⟨z,ne,fun h => ?_⟩
  funext j
  have e := hz (h,j)
  simp only [rows,sub_dotProduct,single_dotProduct,sub_eq_zero] at e
  exact e

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
