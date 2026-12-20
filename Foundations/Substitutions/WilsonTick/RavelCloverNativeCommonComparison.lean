import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonBudget

/-! # One upper bound for every comparison family on a physical strip -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]
variable {N p c d H m : ℕ} {x : Site (ravelLattice g slope N p)}
  {Y : I → Chain (ravelLattice g slope N p)}


def comparisonDepth (q n : ℕ) := q*(1+n)+1

def Comparisons (g : GaugeGroup) (slope : ℝ) (N p c d H n q : ℕ)
    (C B : ℝ) (x : Site (ravelLattice g slope N p)) : Prop :=
  ∀ (J : Type) [Fintype J] (Y : J → Chain (ravelLattice g slope N p)),
    (∀ i, Strip d H (Y i).sites) →
    ∀ y : J, (Y y).count = n → Apart (2*d+1) (Y y).sites →
    ∀ v : J → ℝ, (∀ i, v i ≠ 0 → (Y i).count < n ∧ Apart (2*d+1) (Y i).sites) →
    ∀ L : ℝ, 0 < L → unitCost g slope C N p ^ 2 ≤ L^q →
    profile g slope N p c x (Y y) 1 ≤
      2*B*(∑ i, |v i|)^2 + 2*L^(q+1)*before g slope N p Y y v + 1

theorem comparison_assembly (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {n q : ℕ} {C B : ℝ} (bp : 0 ≤ B)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (fit : 2*comparisonDepth q n*c+H ≤ half N p)
    (short : ∀ z : Chain (ravelLattice g slope N p), z.count ≤ n → Strip d (c+H) z.sites →
      Apart (2*d+1) z.sites → diag g slope N p z.sites ≤ B)
    (cap : ∀ y : Chain (ravelLattice g slope N p), Strip d H y.sites →
      Apart (2*d+1) y.sites → ∀ k, k*c+H ≤ half N p →
        profile g slope N p c x y k ≤ (unitCost g slope C N p ^ 2)^(k+y.count)) :
    Comparisons g slope N p c d H n q C B x := by
  intro J inst Z hz' y count gap v support L lp pay
  let K := columnKernel g slope N p c x Z
  let h := comparisonDepth q n
  have hp : 1 ≤ h := Nat.succ_pos _
  obtain ⟨D,r,u,res⟩ := common_column hs hz hd hx hz' hp fit
  have room : h*c+H ≤ half N p :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right c (by omega : h ≤ 2*h)) H).trans fit
  have lh : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have small : ∀ i, v i ≠ 0 → K i i 1 ≤ B := by
    intro i ne
    obtain ⟨sz,ai⟩ := support i ne
    have size : c+H ≤ (ravelLattice g slope N p).val :=
      (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ hp) H).trans (room.trans lh)
    have f := insert_window (z := Z i) hx (hz' i) ai size
    unfold K
    rw [column_diag hz]
    exact short (push c x (Z i)) (by unfold push; dsimp; omega) f.1 f.2
  have large : K y y (q*(1+n)+1) ≤ (unitCost g slope C N p ^ 2)^(q*(1+n)+1+n) := by
    unfold K
    rw [column_diag hz]
    have z := cap (Z y) (hz' y) gap h room
    rw [count] at z
    exact z
  rw [before_eq (c := c) (x := x),← column_diag (Y := Z) (i := y) hz]
  exact res.compare y v (by positivity) bp (k := q*(1+n)) (by unfold h comparisonDepth; omega)
    small large (depth_cost (sq_nonneg _) pay)

theorem common_estimate (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ C > 0, ∀ᶠ N in atTop, ∀ p c d H n q, ∀ x : Site (ravelLattice g slope N p),
      1 ≤ d → Strip d c (fun _ : Fin 1 => x) →
      2*comparisonDepth q n*c+H ≤ half N p →
      ∀ B : ℝ, 0 ≤ B →
      (∀ z : Chain (ravelLattice g slope N p), z.count ≤ n → Strip d (c+H) z.sites →
        Apart (2*d+1) z.sites → diag g slope N p z.sites ≤ B) →
      Comparisons g slope N p c d H n q C B x := by
  obtain ⟨C,cp,h⟩ := profile_ceiling hg hs
  obtain ⟨_,_,env⟩ := envelope_control hg hs
  refine ⟨C,cp,?_⟩
  filter_upwards [h,env] with N cap e p c d H n q x hd hx fit B bp sh
  exact comparison_assembly hs.le e.2.2.1 bp hd hx fit sh (fun y => cap p c d H x y hd hx)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
#print axioms Foundations.Substitutions.WilsonTick.CloverNative.Recut.common_estimate
