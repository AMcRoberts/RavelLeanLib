import research.LocalWilsonAction

/-! Applying the spin correspondence twice returns the multiplier
component. Its internal action on that component is retained. -/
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
open Betti.Central Betti.ThetaTest ArithmeticDiagram
open scoped NumberField.AdeleRing
local notation "R" => 𝔸ᶠ[ℚ]
variable {p : ℕ} (v : Surface.Away ℚ p bad)

theorem spin_square :
    ∃ q : ℚˣ, 0 < (q.val : ℝ) ∧
      component (symbol v false) * component (symbol v false) = rational q := by
  obtain ⟨a,u,hu,eq⟩ := signed_prime v.val
  have principal : cl (u^2) = 1 := level_one _ (scalar_level u hu)
  have nz : (a.val : ℝ) ≠ 0 := by exact_mod_cast a.ne_zero
  refine ⟨a^2,?_,?_⟩
  · rw [Units.val_pow_eq_pow_val,Rat.cast_pow]
    exact sq_pos_of_ne_zero nz
  let π := localUniformizer ℚ v.val
  change cl π * cl π = cl (scalarMap (a^2))
  unfold π
  rw [eq,← map_mul,← pow_two,mul_pow,map_pow scalarMap,map_mul,principal]
  exact _root_.mul_one (cl (scalarMap a ^ 2))

theorem double_support {g : Global ℚ} {u : Component} {a b : GroupAt}
    (ha : a ∈ principalFour) (hb : b ∈ principalFour)
    (hit : supported u (g * (1,a * symbol v false) * (1,b * symbol v false))) :
    supported u g := by
  obtain ⟨q,pos,sq⟩ := spin_square v
  obtain ⟨c,eq,t,ht,tm⟩ := hit
  let s := symbol v false
  change component (g.2*(a*s)*(b*s)) * u = _ at eq
  change realAt (g.1*1*1) = _ at tm
  rw [mul_one,mul_one] at tm
  rw [map_mul,map_mul,map_mul,map_mul,level_one _ ha,level_one _ hb,
    _root_.one_mul (component s),mul_assoc (component g.2) (component s),sq,
    mul_right_comm (component g.2) (rational q) u] at eq
  refine ⟨c/q,?_,(q.val:ℝ)*t,mul_pos pos ht,?_⟩
  · rw [map_div,eq_div_iff_mul_eq']
    exact eq
  rw [tm,Units.val_div_eq_div_val,Rat.cast_div,← mul_assoc,div_mul_cancel₀ _ pos.ne']

private theorem next_sheet (t : ℕ → GroupAt) (n : ℕ) (f : MultiPrime.Lift t n)
    (g : Global ℚ)
    (live : adelic (level t n) (analyticHecke (level t n) (symbol v false) f).val g ≠ 0) :
    ∃ a ∈ principalFour, adelic (level t n) f.val (g*(1,a * symbol v false)) ≠ 0 := by
  let L := level t n
  let s := symbol v false
  have full : Function.Bijective (fun j : Sheets L s =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L s)) := by
    rw [show (fun j : Sheets L s =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L s)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  change adelic L (sectionHecke L s f.val) g ≠ 0 at live
  rw [section_translation L s _ full,Finset.sum_apply] at live
  obtain ⟨j,_,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero live
  have sub : L ≤ principalFour := inf_le_left
  exact ⟨(Quotient.out j).val,sub (Quotient.out j).property,ne⟩

theorem return_support (t : ℕ → GroupAt) (n : ℕ) (w : Paths t n) :
    let L := level t n
    let T := analyticHecke L (symbol v false)
    let f := translated t n w
    ∀ g, adelic L (T (T f)).val g ≠ 0 → supported (component (move t n w)) g := by
  intro L T f g live
  obtain ⟨a,ha,arr⟩ := next_sheet v t n (T f) g live
  obtain ⟨b,hb,act⟩ := next_sheet v t n f _ arr
  exact double_support v ha hb (translate_support _ w _ act)

#print axioms spin_square
#print axioms double_support
#print axioms return_support
end
end Foundations.Logic.Survival.ExactWilson.Local
