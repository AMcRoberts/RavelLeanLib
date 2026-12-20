import Foundations.Substitutions.WilsonTick.RavelCloverNativeCommonCount

/-! # Low gains cannot supply a large cross term between two bounded tails -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
open scoped MatrixOrder InnerProductSpace
variable {I : Type} [Fintype I]
variable {N p c d H m : ℕ} {x : Site (ravelLattice g slope N p)}
  {Y : I → Chain (ravelLattice g slope N p)}


omit [Fintype I] in
theorem shared_weight {D : ℕ} {r : Fin D → ℝ} {u : I → Fin D → ℝ}
    {K : I → I → ℕ → ℝ} (q : Resolves K m r u) (hm : 1 ≤ m)
    (i j : I) {A γ : ℝ} (gp : 0 ≤ γ) (hi : K i i 0 ≤ A) (hj : K j j 0 ≤ A) :
    |K i j 1| ≤ γ*A + |∑ p ∈ Finset.univ.filter (fun p => γ < r p), u i p*u j p*r p| := by
  let f := fun p => u i p * u j p * r p
  let T := Finset.univ.filter fun p => ¬ γ < r p
  have low : |∑ p ∈ T, f p| ≤ γ*A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let b := fun p => γ/2 * (u i p^2 + u j p^2)
    have le (p) (hp : p ∈ T) : |f p| ≤ b p := by
      have small := le_of_not_gt (Finset.mem_filter.mp hp).2
      unfold f b
      rw [abs_mul,abs_of_nonneg (q.1 p)]
      refine (mul_le_mul_of_nonneg_left small (abs_nonneg _)).trans ?_
      rw [abs_mul]
      have h := mul_nonneg gp (sq_nonneg (|u i p| - |u j p|))
      rw [sub_sq,sq_abs,sq_abs] at h
      linarith
    refine (Finset.sum_le_sum le).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
      (f := b) (fun p _ _ => by unfold b; positivity)).trans ?_
    rw [q.diagonal i (by omega : 0+1 ≤ 2*m)] at hi
    rw [q.diagonal j (by omega : 0+1 ≤ 2*m)] at hj
    simp only [pow_zero,mul_one] at hi hj
    unfold b
    rw [← Finset.mul_sum,Finset.sum_add_distrib]
    linarith [mul_le_mul_of_nonneg_left hi gp,mul_le_mul_of_nonneg_left hj gp]
  have split := Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => γ < r p) f
  rw [q.2 i j 1 (by omega)]
  simp only [pow_one]
  unfold f at split
  rw [← split,add_comm]
  exact (abs_add_le _ _).trans (add_le_add low le_rfl)

variable {n : ℕ}

theorem shifted_tail {s : ℝ} {y : Sites g slope N p n} {R j : ℕ}
    (w : Window g slope N p n R s y) (h : j ≤ N+2)
    (big : (R+1)*(N+2) ≤ half N p) :
    Window g slope N p n (R+1) s (advance y j) := by
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  rw [Nat.succ_mul] at big
  have eq (i) : siteTime (advance y j i) = siteTime (y i)+j := by
    have b := w.1 i
    exact forward_time _ (by omega)
  constructor
  · intro i
    rw [eq,Nat.succ_mul]
    have := w.1 i
    omega
  · intro i l ne
    rw [eq,eq]
    have := w.2 i l ne
    omega

theorem motion_translated {N p n c j : ℕ}
    (x : Site (ravelLattice g slope N p)) (y : Sites g slope N p n) :
    traceDiff (inserted g slope N p c x y) 5 j =
      traceDiff (inserted g slope N p c x (advance y j)) 5 0 := by
  have e (a) : inserted g slope N p c x y (j+a) =
      inserted g slope N p c x (advance y j) a := by
    unfold inserted
    rw [advance_add]
  simpa only [Nat.add_zero,e] using diff_translate (inserted g slope N p c x y) j 0 5

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
