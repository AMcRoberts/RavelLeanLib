import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodColumn

/-! # Successive growth and the mass above every fixed gain threshold -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}



theorem high_weight {D : ℕ} {w r : Fin D → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A γ : ℝ} (mass : ∑ i, w i ≤ A) (gp : 0 ≤ γ)
    (large : 2*A*γ < ∑ i, w i * r i) :
    A*γ < ∑ i ∈ Finset.univ.filter (fun i => γ < r i), w i * r i := by
  have low : ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < r i), w i*r i ≤ A*γ := by
    refine le_trans (b := ∑ i ∈ Finset.univ.filter (fun i => ¬ γ < r i), w i*γ)
      (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (le_of_not_gt (Finset.mem_filter.mp hi).2) (hw i)) ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => hw i)).trans mass) gp
  have eq := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => γ < r i) (fun i => w i*r i)
  linarith only [low,large,eq]

theorem adjacent (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (fit : (k+2)*c+H ≤ half N p) :
    let S := profile g slope N p c x y
    S (k+1)^2 ≤ S k * S (k+2) := by
  let X := (walk c x y k).sites
  let Y := (walk c x y (k+2)).sites
  have fx : Fits g slope N p X := walk_fit hd hx hy
    ((Nat.add_le_add_right (Nat.mul_le_mul_right c (by omega : k ≤ k+2)) H).trans fit)
  have fy : Fits g slope N p Y := walk_fit hd hx hy fit
  have e : pairing g slope N p (word g slope N p X) (word g slope N p Y) =
      profile g slope N p c x y (k+1) := by
    refine Eq.trans ?_ (walk_gram hz c x y (i := k) (j := k+2) (by omega))
    rw [overlap,joined_moment hz fx fy,Complex.ofReal_re]
  have b := (optimal_cost hs N p (word_cont g slope N p X)).1.2 _ (word_cont g slope N p Y)
  rw [e,← diag_eq hz fx,← diag_eq hz fy] at b
  exact b

theorem growth_chain {S : ℕ → ℝ} {A γ : ℝ} (gp : 0 < γ) (ap : 0 < A)
    (nn : ∀ j ≤ k, 0 ≤ S j) (small : S 0 ≤ A) (large : A*γ < S 1)
    (cs : ∀ j, j+2 ≤ k+1 → S (j+1)^2 ≤ S j * S (j+2)) :
    ∀ j ≤ k, γ*S j < S (j+1) ∧ A*γ^(j+1) < S (j+1) := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨(mul_le_mul_of_nonneg_left small gp.le).trans_lt
      (by rw [mul_comm]; exact large),by simpa using large⟩
  | succ j ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have p : 0 < S (j+1) := (by positivity : 0 < A*γ^(j+1)).trans v
    have q := cs j (by omega)
    have z : γ*S (j+1) < S (j+2) := by
      apply lt_of_mul_lt_mul_left _ (nn j (by omega))
      exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right u p]) q
    exact ⟨z,by rw [pow_succ]; linarith only [mul_lt_mul_of_pos_left v gp,z]⟩

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
