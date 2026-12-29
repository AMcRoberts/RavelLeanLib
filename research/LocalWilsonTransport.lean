import research.LocalWilsonLift

/-! Ordered transport of received Wilson terms. At the j-th step from
the incoming slot, the j-th scheduled correspondence contributes only
when that step's consumption lies in the receiver's causal past. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open MultiPrime.Support SpinHistory
open Foundations.Substitutions.Evolution LorentzChart HistorySupport
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)

variable (t : ℕ → GroupAt) (n : ℕ)

def responseAt (start : ℕ) (f : MultiPrime.Lift t n) : ℕ → MultiPrime.Lift t n
  | 0 => if arrived O s k start y then f else 0
  | j+1 =>
    let a := responseAt start f j
    if heard O s k (start+j) y then a + analyticHecke (level t n) (D j).op a else a

theorem operator_sum (j : ℕ) (f : MultiPrime.Lift t n) (g : Global ℚ) :
    adelic (level t n) (analyticHecke (level t n) (D j).op f).val g =
      ∑ a : Fibre D t n j, adelic (level t n) f.val (g*(1,step D t n j a)) := by
  let L := level t n
  have full : Function.Bijective (fun a : Fibre D t n j =>
      (QuotientGroup.mk (Quotient.out a) : Fibre D t n j)) := by
    rw [show (fun a : Fibre D t n j =>
      (QuotientGroup.mk (Quotient.out a) : Fibre D t n j)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  change adelic L (sectionHecke L (D j).op f.val) g = _
  rw [section_translation L (D j).op _ full,Finset.sum_apply]
  rfl

private theorem combine (g : Global ℚ) (a b : GroupAt) :
    g*(1,a*b) = g*(1,a)*(1,b) := by rw [mul_assoc]; simp

theorem response_sum (start : ℕ) (f : MultiPrime.Lift t n) (m : ℕ) (g : Global ℚ) :
    adelic (level t n) (responseAt D O s k y t n start f m).val g =
      ∑ w : Record D t n m, if visible D t n O s k y start m w then
        adelic (level t n) f.val (g*(1,advance D t n m w)) else 0 := by
  induction m generalizing g with
  | zero =>
    let _ : Unique (Record D t n 0) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique]
    change adelic (level t n) (if arrived O s k start y then f else 0 : MultiPrime.Lift t n).val g =
      if arrived O s k start y then adelic (level t n) f.val (g*1) else 0
    rw [mul_one]
    split
    · rfl
    rw [Submodule.coe_zero,map_zero]
    rfl
  | succ j ih =>
    change _ = ∑ w : Option (Fibre D t n j) × Record D t n j, _
    rw [Fintype.sum_prod_type,Fintype.sum_option,responseAt]
    by_cases active : heard O s k (start+j) y
    · simp only [active,if_true,Submodule.coe_add,map_add,Pi.add_apply,visible,
        and_true,advance,combine]
      rw [operator_sum,ih]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ih _)
    simp only [active,if_false,visible,and_false,advance,Finset.sum_const_zero,add_zero]
    exact ih _

def single (j : ℕ) (a : Fibre D t n j) : ∀ l : ℕ, Record D t n (j+1+l)
  | 0 => (some a,idle D t n j)
  | l+1 => (none,single j a l)

theorem single_step (start j : ℕ) (a : Fibre D t n j) (l : ℕ) :
    advance D t n (j+1+l) (single D t n j a l) = step D t n j a ∧
    (visible D t n O s k y start (j+1+l) (single D t n j a l) ↔
      arrived O s k start y ∧ heard O s k (start+j) y) := by
  induction l with
  | zero =>
    change step D t n j a * advance D t n j (idle D t n j) = _ ∧
      (visible D t n O s k y start j (idle D t n j) ∧ _ ↔ _)
    rw [idle_move,mul_one,idle_iff]
    exact ⟨rfl,Iff.rfl⟩
  | succ l ih => exact ih

theorem step_component (j : ℕ) (a : Fibre D t n j) :
    component (step D t n j a) = component (D j).op := by
  have sub : level t n ≤ principalFour := inf_le_left
  rw [step,map_mul,level_one _ (sub (Quotient.out a).property),
    _root_.one_mul (component (D j).op)]

#print axioms operator_sum
#print axioms response_sum
#print axioms single_step
#print axioms step_component
end
end Foundations.Logic.Survival.ExactWilson.Local
