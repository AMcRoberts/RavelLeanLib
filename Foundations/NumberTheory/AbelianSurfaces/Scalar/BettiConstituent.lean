/- Ravel Project, various models
Cyclic and irreducible smooth finite-place constituents. The maximal
left ideal argument is an existence proof, not a finite algorithm. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiTower
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
noncomputable section
variable {B R V : Type} [Group B] [Field R] [AddCommGroup V] [Module R V]

abbrev Operators (R B : Type) [Field R] [Group B] := MonoidAlgebra R B
abbrev atom (R : Type) [Field R] (b : B) := MonoidAlgebra.of R B b

def relations (π : B →* Module.End R V) (v : V) : Ideal (Operators R B) where
  carrier := {a | MonoidAlgebra.lift R (Module.End R V) B π a v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add,LinearMap.add_apply,ha,hb,add_zero]
  smul_mem' := by
    intro a b hb
    change MonoidAlgebra.lift R (Module.End R V) B π (a*b) v = 0
    rw [map_mul,Module.End.mul_apply,show MonoidAlgebra.lift R (Module.End R V) B π b v = 0 from hb,
      map_zero]

abbrev Constituent (J : Ideal (Operators R B)) := Operators R B ⧸ (J : Submodule _ _)

theorem simple_quotient (π : B →* Module.End R V) (v : V) (nz : v ≠ 0) :
    ∃ J : Ideal (Operators R B), relations π v ≤ J ∧
      IsSimpleModule (Operators R B) (Constituent J) ∧ J.mkQ 1 ≠ 0 := by
  have proper : relations π v ≠ ⊤ := by
    intro h
    have z : (1 : Operators R B) ∈ relations π v := h.symm ▸ Submodule.mem_top
    change MonoidAlgebra.lift R (Module.End R V) B π 1 v = 0 at z
    rw [map_one,Module.End.one_apply] at z
    exact nz z
  obtain ⟨J,m,h⟩ := Ideal.exists_le_maximal _ proper
  refine ⟨J,h,?_,?_⟩
  · exact isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp m)
  · rw [ne_eq,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact fun h => m.ne_top ((Ideal.eq_top_iff_one J).mpr h)

theorem operator_relation (π : B →* Module.End R V) (v : V)
    {J : Ideal (Operators R B)} (le : relations π v ≤ J)
    (a b : Operators R B)
    (h : MonoidAlgebra.lift R (Module.End R V) B π a v =
      MonoidAlgebra.lift R (Module.End R V) B π b v) :
    a • J.mkQ 1 = b • J.mkQ 1 := by
  rw [← map_smul,← map_smul,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  apply le
  change MonoidAlgebra.lift R (Module.End R V) B π (a-b) v = 0
  rw [map_sub,LinearMap.sub_apply,h,sub_self]

theorem eigen_quotient (π : B →* Module.End R V) (v : V)
    {J : Ideal (Operators R B)} (le : relations π v ≤ J)
    {I : Type} [Fintype I] (u : I → B) (c : R) (eig : ∑ i, π (u i) v = c • v) :
    (∑ i, atom R (u i)) • J.mkQ 1 = (algebraMap R (Operators R B) c) • J.mkQ 1 := by
  apply operator_relation π v le
  rw [map_sum,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,
    LinearMap.smul_apply,Module.End.one_apply]
  simpa only [atom,LinearMap.sum_apply,MonoidAlgebra.lift_of] using eig

variable [TopologicalSpace B] [IsTopologicalGroup B]

omit [IsTopologicalGroup B] in
/-- Every vector in the quotient has an open subgroup stabilizer,
not only the original class. -/
theorem quotient_smooth (π : B →* Module.End R V) (v : V)
    (sm : ∀ x, x ∈ smooth π) {J : Ideal (Operators R B)} (le : relations π v ≤ J)
    (w : Constituent J) :
    ∃ K : Subgroup B, IsOpen (K : Set B) ∧ ∀ k ∈ K, atom R k • w = w := by
  obtain ⟨a,rfl⟩ := J.mkQ_surjective w
  obtain ⟨K,o,h⟩ := sm (MonoidAlgebra.lift R (Module.End R V) B π a v)
  refine ⟨K,o,fun k hk => ?_⟩
  have e := operator_relation π v le (atom R k * a) a (by
    rw [map_mul,Module.End.mul_apply,atom,MonoidAlgebra.lift_of]
    exact h k hk)
  simpa only [← map_smul,smul_eq_mul,mul_one] using e

open Simplicial
variable {Γ A : Type} [Group Γ] [Group A]
    [CharZero R]

/-- One quotient retains the entire simultaneous eigensystem.
Each Hecke eigenrelation need only hold modulo boundaries. -/
theorem betti_constituent (α : Γ →* A) (β : Γ →* B) (τ : Γ →* Module.End R V)
    (X : Type) [TopologicalSpace X] [MulAction A X] [ContinuousConstSMul A X]
    (K : Subgroup B) (op : IsOpen (K : Set B)) (compact : IsCompact (K : Set B))
    (n : ℕ) (x : cochains α β τ K X ⦋n+1⦌) (hx : differential α β τ X K (n+1) x = 0)
    (nz : ¬ ∃ y, differential α β τ X K n y = x) :
    ∃ J : Ideal (Operators R B), IsSimpleModule (Operators R B) (Constituent J) ∧
      J.mkQ 1 ≠ 0 ∧
      (∀ w : Constituent J, ∃ H : Subgroup B, IsOpen (H : Set B) ∧ ∀ h ∈ H, atom R h • w = w) ∧
      (∀ k ∈ K, atom R k • J.mkQ 1 = J.mkQ 1) ∧
      ∀ (t : B) [Fintype (Sheets K t)] {I : Type} [Fintype I] (rep : I → K),
        Function.Bijective (fun i => (QuotientGroup.mk (rep i) : Sheets K t)) →
        ∀ c : R, (∃ y, differential α β τ X K n y = onCochains K t α β τ X _ x - c • x) →
        (∑ i, atom R ((rep i).val*t)) • J.mkQ 1 = (algebraMap R (Operators R B) c) • J.mkQ 1 := by
  let v := realize α β τ X K op n x hx
  let π := towerAction α β τ X n
  have live : v ≠ 0 := fun e => nz ((realize_zero α β τ X K op compact n x hx).mp e)
  obtain ⟨J,le,simple,one⟩ := simple_quotient π v live
  refine ⟨J,simple,one,quotient_smooth π v (tower_smooth α β τ X n) le,?_,?_⟩
  · intro k hk
    have eq := operator_relation π v le (atom R k) 1 (by
      rw [atom,MonoidAlgebra.lift_of,map_one,Module.End.one_apply]
      exact realize_fixed α β τ X K op n x hx k hk)
    simpa only [one_smul] using eq
  · intro t _ I _ rep full c eig
    obtain ⟨y,hy⟩ := eig
    exact eigen_quotient π v le _ c (realize_hecke α β τ X K op n x hx t rep full c y hy)
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
