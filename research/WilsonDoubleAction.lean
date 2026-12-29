import research.WilsonSquareShift
import research.LocalWilsonAction

/-! On a common refinement containing both spin shifts, each application
of the unaveraged Hecke operator contributes the same sheet count. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
local notation "Θ" => adelic principalFour thetaBase.val

variable (t : ℕ → GroupAt)
def Represented (n : ℕ) (W : GroupAt) : Prop :=
  ∀ a : principalFour, ∃ x : Paths t n, ∃ k : principalFour, a.val * W = move t n x * k.val

theorem Represented.later {t : ℕ → GroupAt} {n m : ℕ} {W : GroupAt}
    (old : Represented t n W) (le : n ≤ m) : Represented t m W := by
  induction m,le using Nat.le_induction with
  | base => exact old
  | succ j _ ih =>
    intro a
    obtain ⟨x,k,e⟩ := ih a
    exact ⟨(none,x),k,e⟩

theorem Represented.push {t : ℕ → GroupAt} {n : ℕ} {W : GroupAt}
    (old : Represented t n W) :
    Represented t (n+1) (t n * W) := by
  intro a
  obtain ⟨v,hv⟩ := sheet_factor (t n) a
  obtain ⟨x,k,e⟩ := old v
  refine ⟨(some (QuotientGroup.mk a),x),k,?_⟩
  change _ = (moves (t n) (QuotientGroup.mk a) * move t n x) * k.val
  rw [← mul_assoc,hv,mul_assoc,e,mul_assoc]

theorem Represented.form {t : ℕ → GroupAt} {n : ℕ} {W : GroupAt}
    (old : Represented t n W) :
    ∃ f : MultiPrime.Lift t n, ∀ g, adelic (level t n) f.val g = Θ (g*(1,W)) := by
  obtain ⟨x,k,h⟩ := old 1
  rw [Subgroup.coe_one,one_mul] at h
  refine ⟨translated t n x,?_⟩
  intro g
  have eq : ((1 : Arch ℚ),W) = (1,move t n x) * (1,k.val) := Prod.ext (one_mul _).symm h
  unfold translated
  rw [thetaTranslate_eval,eq,← mul_assoc]
  exact ((adelic_laws principalFour thetaBase.val).2.1 _ _ k.property).symm

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)

theorem repeated (n m : ℕ) (x : Paths t n) {j l : ℕ}
    (jl : j < l) (lm : l < m) (same : (D l).op = (D j).op) :
    let u := ordered D t n
    let w := move t n x
    Represented u (n+m) ((D j).op * w) ∧
    Represented u (n+m) ((D j).op * ((D j).op * w)) := by
  intro u w
  have base : Represented u (n+j) w := by
    intro a
    obtain ⟨p,k,h⟩ := ordered_word D t n x j (idle D t n j) a
    rw [idle_move,one_mul] at h
    exact ⟨p,k,h⟩
  have first := base.push
  change Represented u (n+j+1) (ordered D t n (n+j) * w) at first
  rw [Local.next] at first
  have prev := first.later (show n+j+1 ≤ n+l from Nat.add_le_add_left jl n)
  have second := prev.push
  change Represented u (n+l+1) (ordered D t n (n+l) * _) at second
  rw [Local.next,same] at second
  have le : n+l+1 ≤ n+m := Nat.add_le_add_left lm n
  exact ⟨prev.later ((Nat.le_succ _).trans le),second.later le⟩

private theorem assoc (g : Global ℚ) (a b : GroupAt) :
    g * (1,a*b) = g * (1,a) * (1,b) := by rw [mul_assoc]; simp

theorem double_action (n : ℕ) (s W : GroupAt)
    (first : Represented t n (s*W)) (second : Represented t n (s*(s*W)))
    (f : MultiPrime.Lift t n) (hf : ∀ g, adelic (level t n) f.val g = Θ (g*(1,W))) :
    let L := level t n
    let T := analyticHecke L s
    ∀ g, adelic L (T (T f)).val g =
      (Fintype.card (Sheets L s) : ℂ)^2 * Θ (g*(1,s*s)*(1,W)) := by
  intro L T
  let N : ℂ := Fintype.card (Sheets L s)
  obtain ⟨f₁,h₁⟩ := first.form
  obtain ⟨f₂,h₂⟩ := second.form
  have a : T f = N • f₁ := by
    apply Subtype.ext
    apply actual_action s f.val f₁.val
    intro g
    rw [h₁,hf,assoc]
  have b : T f₁ = N • f₂ := by
    apply Subtype.ext
    apply actual_action s f₁.val f₂.val
    intro g
    rw [h₂,h₁,assoc]
  intro g
  rw [a,map_smul,b,smul_smul,Submodule.coe_smul_of_tower,map_smul,Pi.smul_apply,
    smul_eq_mul,h₂,← mul_assoc s s W,assoc,← pow_two]

#print axioms repeated
#print axioms double_action
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
