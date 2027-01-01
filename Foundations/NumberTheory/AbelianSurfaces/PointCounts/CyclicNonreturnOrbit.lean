import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicRepeatLift

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ} (p : LocalHecke.Prime)
local notation "K" => (glK p n)
local notation "R" => (ResField p)
local notation "O" => (LocalInt p)
local notation "L" => (LocalField p)
local notation "Γ" => GL (Fin n) ℤ


namespace Individual
open Rat.HeightOneSpectrum Scalar.Betti.Central
variable [NeZero n]
variable (w : LocalHecke.Prime) (F : Finset LocalHecke.Prime)
local notation "Y" => glHecke p n (n-1)
local notation "X" => glHecke p n 1
local notation "D" => Sheets K Y

theorem clear_column (hp : p ∉ F) (ne : p ≠ w) (hn : 1 < n)
    (k : K) (pivot : ∃ i, i ≠ 0 ∧ (reduceK p n k).val i (last n) ≠ 0) :
    ∃ l : K, stabilizes p w F l ∧
      ∀ i, i ≠ last n → (reduceK p n (l*k)).val i (last n) = 0 := by
  have hlast : last n ≠ 0 := by
    intro e
    have bad : n-1 = 0 := congrArg Fin.val e
    omega
  have start : ∃ l : K, stabilizes p w F l ∧
      (reduceK p n (l*k)).val (last n) (last n) ≠ 0 := by
    by_cases z : (reduceK p n k).val (last n) (last n) = 0
    · obtain ⟨j,hj,nz⟩ := pivot
      have diff : last n ≠ j := fun h => nz (h ▸ z)
      obtain ⟨l,h,e⟩ := lift_transvection p w F hp ne _ _ diff hj 1
      refine ⟨l,h,?_⟩
      rw [map_mul,Units.val_mul,e,Matrix.transvection_mul_apply_same,z,zero_add,one_mul]
      exact nz
    exact ⟨1,stable_one p w F,by rw [one_mul]; exact z⟩
  have go (s : Finset (Fin n)) : ∃ l : K, stabilizes p w F l ∧
      (reduceK p n (l*k)).val (last n) (last n) ≠ 0 ∧
      ∀ i ∈ s, i ≠ last n → (reduceK p n (l*k)).val i (last n) = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨l,h,e⟩ := start
      exact ⟨l,h,e,fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s out ih =>
      obtain ⟨l,h,nz,clear⟩ := ih
      by_cases hi : i = last n
      · refine ⟨l,h,nz,fun j hj diff => clear j ?_ diff⟩
        exact (Finset.mem_insert.mp hj).resolve_left (fun he => diff (he.trans hi))
      let M := (reduceK p n (l*k)).val
      let a := -M i (last n) / M (last n) (last n)
      obtain ⟨m,hm,e⟩ := lift_transvection p w F hp ne _ _ hi hlast a
      have eq : (reduceK p n (m*l*k)).val = transvection i (last n) a * M := by
        rw [mul_assoc,map_mul,Units.val_mul,e]
      refine ⟨m*l,stable_mul p w F hm h,?_,?_⟩
      · rw [eq,Matrix.transvection_mul_apply_of_ne _ _ _ _ (Ne.symm hi)]
        exact nz
      intro j hj diff
      rw [eq]
      rcases Finset.mem_insert.mp hj with e | mem
      · subst j
        rw [Matrix.transvection_mul_apply_same]
        unfold a
        rw [div_mul_cancel₀ _ nz,add_neg_cancel]
      rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ (fun h : j = i => out (h ▸ mem))]
      exact clear _ mem diff
  obtain ⟨l,h,_,all⟩ := go Finset.univ
  exact ⟨l,h,fun i => all i (Finset.mem_univ _)⟩

theorem nonreturn_orbit (hp : p ∉ F) (ne : p ≠ w) (hn : 1 < n)
    (a b : D)
    (ha : ∃ i, i ≠ 0 ∧ (reduceK p n a.out).val i (last n) ≠ 0)
    (hb : ∃ i, i ≠ 0 ∧ (reduceK p n b.out).val i (last n) ≠ 0) :
    ∃ l : K, stabilizes p w F l ∧ l • a = b := by
  obtain ⟨l,hl,ea⟩ := clear_column p w F hp ne hn a.out ha
  obtain ⟨m,hm,eb⟩ := clear_column p w F hp ne hn b.out hb
  have eq : l • a = m • b := by
    calc
      _ = (QuotientGroup.mk (l * a.out) : D) :=
        congrArg (fun x : D => l • x) (Quotient.out_eq' a).symm
      _ = QuotientGroup.mk (m * b.out) := QuotientGroup.eq.mpr (col_overlap p _ _ _ ea eb)
      _ = _ := congrArg (fun x : D => m • x) (Quotient.out_eq' b)
  exact ⟨m⁻¹*l,stable_mul p w F (stable_inv p w F hm) hl,by rw [mul_smul,eq,inv_smul_smul]⟩

#print axioms nonreturn_orbit
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
