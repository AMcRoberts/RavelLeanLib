import Foundations.Substitutions.WilsonTick.RavelCloverNativeUVSpread

/-! # Wilson reflection controls the cost of every displaced physical cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}


namespace UV
variable {N p A B : ℕ} {s t : ℝ}


def oddRead (g : GaugeGroup) (slope : ℝ) (N p j : ℕ) :=
  read g slope N p (2*j+1)

theorem drop_order (hs : 0 < slope) {i j : ℕ} (lo : 1 ≤ i) (ij : i ≤ j)
    (fit : 2*(j+1)+1 ≤ (p+1)*(N+2)) :
    let X := oddRead g slope N p
    X j - X (j+1) ≤ X i - X (i+1) := by
  intro X
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have c : X (j+1)^2 ≤ X j * X (j+2) :=
      reflect_three hs (by omega) (by omega) (by omega) fit (by omega)
    have a : 0 ≤ X (j+1) := (read_order hs.le N p lo (by omega : i ≤ j+1) (by omega)).1
    have b : 0 ≤ X (j+2) := (read_order hs.le N p lo (by omega : i ≤ j+2) fit).1
    have d : 0 ≤ X j := (read_order hs.le N p lo hj (by omega)).1
    apply le_trans _ (ih (by omega))
    nlinarith only [c,a,b,d,sq_nonneg (X j-X (j+2))]

theorem cut_secant (hs : 0 < slope) {i j k : ℕ} (lo : 1 ≤ i) (ij : i ≤ j)
    (jk : j ≤ k) (fit : 2*k+1 ≤ (p+1)*(N+2)) :
    let X := oddRead g slope N p
    ((j:ℝ)-i)*(X j-X k) ≤ ((k:ℝ)-j)*(X i-X j) := by
  intro X
  by_cases eq : j = k
  · subst k; simp
  have left : ((j:ℝ)-i)*(X j-X (j+1)) ≤ X i-X j := by
    induction ij using Nat.decreasingInduction with
    | self => simp
    | of_succ i hi ih =>
      have b : X j-X (j+1) ≤ X i-X (i+1) := drop_order hs lo hi.le (by omega)
      specialize ih (by omega)
      push_cast at ih
      linarith only [ih,b]
  have right : X j-X k ≤ ((k:ℝ)-j)*(X j-X (j+1)) := by
    clear eq
    induction k,jk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have b : X k-X (k+1) ≤ X j-X (j+1) := drop_order hs (lo.trans ij) hk fit
      specialize ih (by omega)
      push_cast
      linarith only [ih,b]
  have ji : (i:ℝ) ≤ j := by exact_mod_cast ij
  have kj : (j:ℝ) ≤ k := by exact_mod_cast jk
  refine (mul_le_mul_of_nonneg_left right (sub_nonneg.mpr ji)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left left (sub_nonneg.mpr kj)

end UV

end
end Foundations.Substitutions.WilsonTick.CloverNative
