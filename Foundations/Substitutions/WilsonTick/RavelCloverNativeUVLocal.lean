import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSpline

/-! # The full stencil has a known positive mass on the original Wilson interval -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


variable {m o : ℕ → ℕ} {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ}
open CloverSplit (nested nested_limit nested_mesh)

open scoped InnerProductSpace
variable {ρ : Measure ℝ}

variable {X : ℝ → ℝ} {d : ℝ}

theorem inside_difference (x : Integrable (sheet X) future) (ht : 0 ≤ t)
    (hd : 0 ≤ d) (j : ℕ) :
    let f := fun u => difference (fun v => stencil v u) d j t * X u
    Integrable f future ∧ (∫ u, f u ∂future) = difference (inserted X) d j t := by
  induction j generalizing t with
  | zero => exact ⟨stencil_integrable x ht,rfl⟩
  | succ j ih =>
    obtain ⟨a,b⟩ := ih ht
    obtain ⟨c,e⟩ := ih (add_nonneg ht hd)
    simp only [difference,sub_mul]
    exact ⟨a.sub c,by rw [integral_sub a c,b,e]⟩

theorem placed_integral (x : Integrable (sheet X) future) (ht : 0 ≤ t)
    (hd : 0 ≤ d) :
    Integrable (fun u => placedKernel d t u * X u) future ∧
    (∫ u, placedKernel d t u * X u ∂future) = difference (inserted X) d 8 t :=
  inside_difference x ht hd 8

theorem unit_inserted (ht : 0 ≤ t) :
    inserted (fun _ => 1) t = Real.exp (-t) := by
  simpa [inserted,cooled,inverseMass] using stencil_integral ht 0

theorem unit_difference (ht : 0 ≤ t) (hd : 0 ≤ d) (k : ℕ) :
    difference (inserted (fun _ => 1)) d k t = Real.exp (-t)*(1-Real.exp (-d))^k := by
  induction k generalizing t with
  | zero => simpa [difference] using unit_inserted ht
  | succ k ih =>
    simp only [difference,ih ht,ih (add_nonneg ht hd),neg_add,Real.exp_add,pow_succ]
    ring

def price (t d : ℝ) := Real.exp (-t)*(1-Real.exp (-d))^8

theorem placed_mass (ht : 0 ≤ t) (hd : 0 ≤ d) :
    Integrable (placedKernel d t) future ∧ (∫ u, placedKernel d t u ∂future) = price t d := by
  have i : Integrable (sheet (fun _ => 1)) future := by
    apply Integrable.of_integral_ne_zero
    change inserted (fun _ => 1) 0 ≠ 0
    rw [unit_inserted le_rfl]
    positivity
  obtain ⟨a,b⟩ := placed_integral i ht hd
  rw [unit_difference ht hd] at b
  simpa only [mul_one,price] using And.intro a b

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.UV.placed_mass
