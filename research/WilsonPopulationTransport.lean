import research.WilsonPopulationSurvival

/-! A source-level stabilizer can be pushed through any earlier word.
Each step changes the representative of the same double coset operation
at that step. It never changes the observer or the birth index. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.Collective
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram SheetSelection
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (n : ℕ)
local notation "L₀" => level t n

theorem factor (j : ℕ) (k : L₀) :
    ∃ a : Fibre D t n j, ∃ u : L₀, k.val * (D j).op = step D t n j a * u.val := by
  let a : Fibre D t n j := QuotientGroup.mk k
  have eq : (QuotientGroup.mk (Quotient.out a) : Fibre D t n j) = QuotientGroup.mk k :=
    Quotient.out_eq' a
  rw [QuotientGroup.eq,mem_overlap] at eq
  refine ⟨a,⟨_,eq⟩,?_⟩
  change k.val * (D j).op = (Quotient.out a).val * (D j).op *
    ((D j).op⁻¹ * ((Quotient.out a)⁻¹*k : L₀).val * (D j).op)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]

theorem absorb (k : L₀) (m : ℕ) (w : Record D t n m) :
    ∃ z : Record D t n m, ∃ u : L₀,
      k.val * advance D t n m w = advance D t n m z * u.val := by
  induction m generalizing k with
  | zero =>
    refine ⟨(),k,?_⟩
    change k.val * 1 = 1 * k.val
    rw [one_mul,mul_one]
  | succ j ih =>
    change Option (Fibre D t n j) × Record D t n j at w
    obtain ⟨_|a,w⟩ := w
    · obtain ⟨z,u,h⟩ := ih k w
      exact ⟨(none,z),u,h⟩
    obtain ⟨b,r,h⟩ := factor D t n j (k * Quotient.out a)
    obtain ⟨z,u,e⟩ := ih r w
    refine ⟨(some b,z),u,?_⟩
    change k.val * (step D t n j a * advance D t n j w) =
      (step D t n j b * advance D t n j z) * u.val
    rw [← mul_assoc,step,← mul_assoc,← Subgroup.coe_mul,h,mul_assoc,e,mul_assoc]

def generated (m : ℕ) (u : GroupAt) :=
  ∃ w : Record D t n m, ∃ k : L₀, u = advance D t n m w * k.val

theorem preserve {m q : ℕ} (le : m ≤ q) {u : GroupAt}
    (hu : generated D t n m u) : generated D t n q u := by
  induction q,le using Nat.le_induction with
  | base => exact hu
  | succ q _ ih =>
    obtain ⟨w,k,e⟩ := ih
    exact ⟨(none,w),k,e⟩

theorem push {j : ℕ} {u : GroupAt} (hu : generated D t n j u) :
    generated D t n (j+1) ((D j).op*u) := by
  obtain ⟨w,k,e⟩ := hu
  obtain ⟨a,r,h⟩ := factor D t n j 1
  rw [Subgroup.coe_one,one_mul] at h
  obtain ⟨z,v,hv⟩ := absorb D t n r j w
  refine ⟨(some a,z),v*k,?_⟩
  change (D j).op*u = (step D t n j a * advance D t n j z) * (v*k : L₀).val
  rw [e,h,Subgroup.coe_mul,mul_assoc (step D t n j a),← mul_assoc r.val,hv]
  simp only [mul_assoc]

theorem repeated_words {j l m : ℕ} (jl : j < l) (lm : l < m) (same : (D l).op = (D j).op) :
    generated D t n m 1 ∧ generated D t n m (D j).op ∧
    generated D t n m ((D j).op * (D j).op) := by
  have root : generated D t n j 1 :=
    ⟨idle D t n j,1,by rw [idle_move,Subgroup.coe_one,mul_one]⟩
  have once := push D t n root
  rw [mul_one] at once
  have twice := push D t n (preserve D t n (show j+1 ≤ l from jl) once)
  rw [same] at twice
  exact ⟨preserve D t n (jl.trans lm).le root,
    preserve D t n (show j+1 ≤ m from jl.trans lm) once,preserve D t n lm twice⟩

#print axioms absorb
#print axioms repeated_words
end
end Foundations.Logic.Survival.ExactWilson.Local.Collective
