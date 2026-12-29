import research.WilsonDoubleAction
import research.WilsonRepeat
import research.LocalWilsonReturn

/-! Exact return on the incoming component of one Wilson slot. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

local notation "Θ" => adelic principalFour thetaBase.val
variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "s₀" => symbol v false

theorem in_class (W : GroupAt) (g : Global ℚ) (hit : Θ (g*(1,W)) ≠ 0) :
    supported (component W) g := by
  obtain ⟨q,eq,sgn⟩ := base_support (g*(1,W)) hit
  change component (g.2*W)*1 = _ at eq
  change ∃ b : ℝ, 0 < b ∧ realAt (g.1*1) = (q.val:ℝ)*b at sgn
  rw [_root_.mul_one (component (g.2*W)),map_mul] at eq
  rw [mul_one] at sgn
  exact ⟨q,eq,sgn⟩

private theorem square_in_class (W : GroupAt) (g : Global ℚ)
    (hit : Θ (g*(1,s₀*s₀)*(1,W)) ≠ 0) :
    supported (component W) g := by
  apply double_support v (principalFour.one_mem) (principalFour.one_mem)
  rw [one_mul,mul_assoc,show ((1 : Arch ℚ),s₀)*(1,s₀) = (1,s₀*s₀) from Prod.ext (one_mul _) rfl]
  exact in_class _ _ hit

/-- Both functions vanish outside the incoming component. The residual
is nonzero inside it for every scalar, including the prescribed square. -/
theorem incoming_difference (t : ℕ → GroupAt) (n : ℕ) (W : GroupAt)
    (flip : ChangesClass v)
    (localUnit : ∃ k : principalFour, mat (loc v.val) W = mat (loc v.val) k.val)
    (first : Represented t n (s₀*W)) (second : Represented t n (s₀*(s₀*W)))
    (f : MultiPrime.Lift t n) (hf : ∀ g, adelic (level t n) f.val g = Θ (g*(1,W))) :
    let L := level t n
    let T := analyticHecke L s₀
    let E := fun h : MultiPrime.Lift t n => adelic L h.val
    (∀ g, ¬ supported (component W) g → E f g = 0 ∧ E (T (T f)) g = 0) ∧
    (∀ c : ℂ, ∃ g, supported (component W) g ∧ E (T (T f)) g ≠ c * E f g) := by
  intro L T E
  let N := (Fintype.card (Sheets L s₀) : ℂ)
  have nz : N^2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have action (g) : E (T (T f)) g = N^2 * Θ (g*(1,s₀*s₀)*(1,W)) :=
    double_action t n s₀ W first second f hf g
  have off (g) (ng : ¬ supported (component W) g) : E f g = 0 ∧ E (T (T f)) g = 0 := by
    have e : E f g = Θ (g*(1,W)) := hf g
    rw [e,action]
    exact ⟨not_not.mp (mt (in_class W g) ng),
      mul_eq_zero_of_right _ (not_not.mp (mt (square_in_class v W g) ng))⟩
  refine ⟨off,?_⟩
  intro c
  by_contra! ok
  apply no_square_on_word v flip.1 W localUnit (c / N^2)
  intro g
  have same : E (T (T f)) g = c * E f g := by
    by_cases h : supported (component W) g
    · exact ok g h
    obtain ⟨a,b⟩ := off g h
    rw [a,b,mul_zero]
  have eq := (action g).symm.trans (same.trans (congrArg (c * ·) (hf g)))
  rw [div_mul_eq_mul_div,eq_div_iff nz,mul_comm _ (N^2)]
  exact eq

theorem moved_off (t : ℕ → GroupAt) (n : ℕ) (W : GroupAt) (flip : ChangesClass v)
    (f : MultiPrime.Lift t n) (hf : ∀ g, adelic (level t n) f.val g = Θ (g*(1,W)))
    (g : Global ℚ) (hg : supported (component W) g) :
    adelic (level t n) (analyticHecke (level t n) s₀ f).val g = 0 := by
  let L := level t n
  have full : Function.Bijective (fun j : Sheets L s₀ =>
      (QuotientGroup.mk (Quotient.out j) : Sheets L s₀)) := by
    rw [show (fun j : Sheets L s₀ => (QuotientGroup.mk (Quotient.out j) : Sheets L s₀)) =
      id from funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  change adelic L (sectionHecke L s₀ f.val) g = 0
  rw [section_translation L s₀ _ full,Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  let k : L := Quotient.out j
  change adelic L f.val (g*(1,k.val*s₀)) = 0
  rw [hf]
  by_contra hit
  obtain ⟨q,pos,e⟩ := same_arch hg (in_class W (g*(1,k.val*s₀)) hit)
  have sub : L ≤ principalFour := inf_le_left
  rw [map_mul,level_one _ (sub k.property),_root_.one_mul (component s₀)] at e
  exact flip.2 (residue_one v flip.1 q pos e)

#print axioms incoming_difference
#print axioms moved_off
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
