import Foundations.Substitutions.WilsonTick.RavelGreenKernel

/-! # Uniform tails for rescaled Green entries -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter Module
noncomputable section

theorem cancel_cost {β C t : ℝ} (hb : 1 ≤ β) (hc : 0 < C) (ht : 1 ≤ t)
    (d m p : ℕ) (hm : d*(d+1) ≤ m) (hp : p ≤ m-d) :
    (C * β^d)^m * (1/(β^(d+1)*t))^(m-d) ≤ C^m / t^p := by
  have bp : 0 < β := by linarith
  have tp : 0 < t := by linarith
  have hd : d ≤ m := by nlinarith
  have hh : d*m ≤ (d+1)*(m-d) := by
    rw [Nat.mul_sub_left_distrib]
    apply Nat.le_sub_of_add_le
    nlinarith
  have h₁ := pow_le_pow_right₀ hb hh
  have h₂ := pow_le_pow_right₀ ht hp
  rw [mul_pow,div_pow,one_pow,mul_pow,← pow_mul,← pow_mul]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) (by positivity)) (by positivity)

def firstLoops {l : ℕ+} {m : ℕ} (hm : m ≤ l.val) : Finset (Fin l.val) :=
  Finset.univ.map (Fin.castLEEmb hm)

def loopBudget (m : ℕ) : ℝ := ∑ j : Fin m, (2*(j.val:ℝ)+4)^2

theorem prefix_cost {l : ℕ+} {m : ℕ} (hm : m ≤ l.val) :
    spineCost (l := l) (firstLoops (l := l) hm) = loopBudget m := by
  rw [spineCost,firstLoops,Finset.sum_map]
  rfl

/-- The number of tested loops is fixed before taking the lattice limit.
The same constants work for all volumes, all pairs of points, and all large
couplings. The Green kernel here is in lattice units. -/
theorem uniform_kernel_tail {g : GaugeGroup} (hg : g.IsSimple) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (p : ℕ) :
    ∃ K > 0, ∃ B > 0, ∃ m : ℕ, ∀ᶠ β : ℝ in atTop, ∀ {l : ℕ+}, m ≤ l.val →
      ∀ x y : Site l, ∀ t : ℝ, 1 ≤ t → (wilsonLaw g l β haar).real
        (largeKernel g l x y (K * (β^(finrank ℝ g.lieAlgebra+1)*t)^2)) ≤ B / t^p := by
  let d := finrank ℝ g.lieAlgebra
  let m := d*(d+1) + p + 2
  have m2 : 2 ≤ m := by unfold m; omega
  have dm : d ≤ m := by unfold m; nlinarith
  obtain ⟨C,hc,h⟩ := kernel_tail hg haar
  have hk : 0 < loopBudget m := by
    have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    exact Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty
  refine ⟨loopBudget m,hk,2 * (3^d*C^m),by positivity,m,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with β hb hβ
  intro l hl x y t ht
  let r := β^(d+1)*t
  have hr : 1 ≤ r := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hβ) ht
  have hp : 0 < r := by linarith
  have card : (firstLoops (l := l) hl).card = m := by simp [firstLoops]
  have e := hb (m2.trans hl) (1/r) (by positivity) (one_div_le_one_div_of_le (by norm_num) hr |>.trans (by norm_num))
    (firstLoops (l := l) hl) (card.symm ▸ dm) x y
  rw [card,prefix_cost,one_div,inv_pow,div_inv_eq_mul] at e
  apply e.trans
  have a := cancel_cost hβ hc ht d m p (by unfold m; omega)
    (by unfold m; rw [Nat.mul_add]; simp; omega)
  rw [one_div] at a
  rw [mul_assoc ((3:ℝ)^finrank ℝ g.lieAlgebra),mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a (by positivity)) (by norm_num)

end
end Foundations.Substitutions.WilsonTick
#print axioms Foundations.Substitutions.WilsonTick.uniform_kernel_tail
