import research.LocalWilsonTransport

/-! The common translation level is independent of the viewing event.
Only records inside the past cone contribute to the local span. -/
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

variable (t : ℕ → GroupAt) (n : ℕ) {I : Type}
    (X : I → Paths t n) (birth : I → ℕ) (m : ℕ)

abbrev Keys (I : Type) := I × Record D t n m

abbrev commonLevel := level (ordered D t n) (n+m)
abbrev Active := {x : Keys D t n m I // visible D t n O s k y (birth x.1) m x.2}

def pathAt (x : Keys D t n m I) : Paths (ordered D t n) (n+m) :=
  (ordered_word D t n (X x.1) m x.2 1).choose

def family (x : Active D O s k y t n birth m) : MultiPrime.Lift (ordered D t n) (n+m) :=
  translated (ordered D t n) (n+m) (pathAt D t n X m x.val)

theorem lift_eval (x : Keys D t n m I) (g : Global ℚ) :
    adelic (commonLevel D t n m) (translated (ordered D t n) (n+m) (pathAt D t n X m x)).val g =
      adelic principalFour thetaBase.val (g * (1,advance D t n m x.2 * move t n (X x.1))) := by
  obtain ⟨v,hv⟩ := (ordered_word D t n (X x.1) m x.2 1).choose_spec
  have eq : ((1 : Arch ℚ),advance D t n m x.2 * move t n (X x.1)) =
      (1,move (ordered D t n) (n+m) (pathAt D t n X m x)) * (1,v.val) :=
    Prod.ext (one_mul _).symm ((one_mul _).symm.trans hv)
  unfold translated
  rw [thetaTranslate_eval,eq,← mul_assoc]
  exact ((adelic_laws principalFour thetaBase.val).2.1 _ _ v.property).symm

theorem evaluation (x : Active D O s k y t n birth m) (g : Global ℚ) :
    adelic (commonLevel D t n m) (family D O s k y t n X birth m x).val g =
      adelic (level t n) (translated t n (X x.val.1)).val
        (g * (1,advance D t n m x.val.2)) := by
  unfold family
  rw [lift_eval]
  unfold translated
  rw [thetaTranslate_eval]
  change adelic principalFour thetaBase.val _ =
    adelic principalFour thetaBase.val (_ * (1,move t n (X x.val.1)))
  rw [mul_assoc]
  simp

theorem nonzero (x : Active D O s k y t n birth m) :
    adelic (commonLevel D t n m) (family D O s k y t n X birth m x).val ≠ 0 :=
  thetaTranslate_nonzero _ _

theorem population_iff :
    Nonempty (Active D O s k y t n birth m) ↔ ∃ i, arrived O s k (birth i) y := by
  constructor
  · rintro ⟨⟨⟨i,w⟩,h⟩⟩
    exact ⟨i,requires_arrival D t n O s k y (birth i) m w h⟩
  rintro ⟨i,reach⟩
  exact ⟨⟨(i,idle D t n m),(idle_iff D t n O s k y (birth i) m).mpr reach⟩⟩

theorem total (i : I) (g : Global ℚ) :
    adelic (level t n) (responseAt D O s k y t n (birth i) (translated t n (X i)) m).val g =
    ∑ w : Record D t n m, if h : visible D t n O s k y (birth i) m w then
      adelic (commonLevel D t n m) (family D O s k y t n X birth m ⟨(i,w),h⟩).val g
      else 0 := by
  rw [response_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split
  · rw [evaluation]
  · rfl

/-- The incoming section and the newly released sheet have disjoint
support at a class-changing spin test. Neither section vanishes. -/
theorem pair_at (i : I) (j l : ℕ) (a : Fibre D t n j)
    (entry : arrived O s k (birth i) y) (consumed : heard O s k (birth i+j) y)
    (test : (D j).slot = 1 ∧ ChangesClass (D j).place) :
    let h := j+1+l
    let L := commonLevel D t n h
    let B := family D O s k y t n X birth h
    ∃ pre post : Active D O s k y t n birth h,
      pre.val = (i,idle D t n h) ∧ post.val = (i,single D t n j a l) ∧
      adelic L (B pre).val ≠ 0 ∧ adelic L (B post).val ≠ 0 ∧
      (∀ g, adelic L (B post).val g =
        adelic L (B pre).val (g*(1,step D t n j a))) ∧
      (∀ g, adelic L (B pre).val g ≠ 0 → adelic L (B post).val g = 0) ∧
      B post ∉ Submodule.span ℂ {B pre} := by
  intro h L B
  obtain ⟨motion,seen⟩ := single_step D O s k y t n (birth i) j a l
  let pre : Active D O s k y t n birth h :=
    ⟨(i,idle D t n h),(idle_iff D t n O s k y (birth i) h).mpr entry⟩
  let post : Active D O s k y t n birth h := ⟨(i,single D t n j a l),seen.mpr ⟨entry,consumed⟩⟩
  have before : adelic L (B pre).val ≠ 0 := nonzero D O s k y t n X birth h pre
  have after : adelic L (B post).val ≠ 0 := nonzero D O s k y t n X birth h post
  have value (g : Global ℚ) :
      adelic L (B post).val g = adelic L (B pre).val (g*(1,step D t n j a)) := by
    rw [evaluation,evaluation]
    change adelic (level t n) (translated t n (X i)).val (g*(1,advance D t n (j+1+l)
      (single D t n j a l))) = adelic (level t n) (translated t n (X i)).val
        (g*(1,step D t n j a)*(1,advance D t n h (idle D t n h)))
    rw [motion,idle_move,show ((1 : Arch ℚ),(1 : GroupAt)) = (1 : Global ℚ) from rfl,mul_one]
  have disjoint (g : Global ℚ) (live : adelic L (B pre).val g ≠ 0) :
      adelic L (B post).val g = 0 := by
    rw [value]
    by_contra both
    obtain ⟨q,pos,eq⟩ := same_arch (translate_support (move (ordered D t n) (n+h)) (pathAt D t n X h pre.val) g live)
      (translate_support (move (ordered D t n) (n+h)) (pathAt D t n X h pre.val) (g*(1,step D t n j a)) both)
    rw [step_component] at eq
    have op : (D j).op = ThetaTest.symbol (D j).place false := by
      unfold Datum.op
      rw [test.1]
      rfl
    rw [op] at eq
    exact test.2.2 (residue_one (D j).place test.2.1 q pos eq)
  refine ⟨pre,post,rfl,rfl,before,after,value,disjoint,?_⟩
  intro mem
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp mem
  obtain ⟨g,hg⟩ := Function.ne_iff.mp before
  have eq := disjoint g hg
  rw [← hc,Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,smul_eq_mul] at eq
  have zero := (mul_eq_zero.mp eq).resolve_right hg
  apply after
  rw [← hc,zero,zero_smul,Submodule.coe_zero,map_zero]

#print axioms lift_eval
#print axioms evaluation
#print axioms nonzero
#print axioms population_iff
#print axioms total
#print axioms pair_at
end
end Foundations.Logic.Survival.ExactWilson.Local
