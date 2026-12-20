import Foundations.Substitutions.WilsonTick.RavelCloverNativePeriodWeight

/-! # Quantitative loss of overlap with bounded test states -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


variable {x : Site (ravelLattice g slope N p)} {y : Chain (ravelLattice g slope N p)}

theorem all_steps (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hy : Strip d H y.sites) (fit : (k+1)*c+H ≤ half N p)
    {A γ : ℝ} (ap : 0 < A) (gp : 0 < γ) (small : diag g slope N p y.sites ≤ A)
    (large : A*γ < diag g slope N p (attach c (fun _ : Fin 1 => x) y.sites)) :
    let S := profile g slope N p c x y
    ∀ j ≤ k, γ*S j < S (j+1) ∧ A*γ^(j+1) < S (j+1) := by
  apply growth_chain gp ap _ small
  · exact large
  · intro j hj
    exact adjacent hs hz hd hx hy
      ((Nat.add_le_add_right (Nat.mul_le_mul_right c hj) H).trans fit)
  · intro j hj
    exact diag_nn hs hz (walk_fit hd hx hy
      ((Nat.add_le_add_right (Nat.mul_le_mul_right c (show j ≤ k+1 by omega)) H).trans fit))

theorem overlap_sq (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {U V : Chain (ravelLattice g slope N p)}
    (hu : Fits g slope N p U.sites) (hv : Fits g slope N p V.sites) :
    overlap g slope N p U V ^ 2 ≤ diag g slope N p U.sites * diag g slope N p V.sites := by
  rw [overlap,joined_moment hz hu hv,Complex.ofReal_re,diag_eq hz hu,diag_eq hz hv]
  exact (optimal_cost hs N p (word_cont _ _ _ _ _)).1.2 _ (word_cont _ _ _ _ _)

theorem lost_overlap (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {γ : ℝ} (gp : 0 < γ)
    (gain : γ * profile g slope N p c x y k < profile g slope N p c x y (k+1))
    (fy : Fits g slope N p (walk c x y k).sites)
    (z : Chain (ravelLattice g slope N p))
    (fz : Fits g slope N p (push c (turn c (side c x k)) z).sites) :
    γ * (overlap g slope N p (walk c x y (k+1)) z)^2 ≤
      profile g slope N p c x y (k+1) *
        diag g slope N p (push c (turn c (side c x k)) z).sites := by
  rw [walk,move_one hz]
  exact (mul_le_mul_of_nonneg_left (overlap_sq hs hz fy fz) gp.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right gain.le (diag_nn hs hz fz))

theorem reverse_side (hx : Strip d c (fun _ : Fin 1 => x))
    (hc : c ≤ (ravelLattice g slope N p).val) (k : ℕ) :
    Strip d c (fun _ : Fin 1 => turn c (side c x k)) := by
  intro i
  unfold side
  split
  · have h := hx i
    change d ≤ siteTime x ∧ siteTime x+d+1 ≤ c at h
    unfold turn
    rw [back_time _ (by omega) hc]
    omega
  · rw [turn_invol]
    exact hx i

theorem lost_mean (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (hd : 1 ≤ d) (hx : Strip d c (fun _ : Fin 1 => x))
    (hc : c ≤ half N p)
    {γ : ℝ} (gp : 0 < γ)
    (gain : γ * profile g slope N p c x y k < profile g slope N p c x y (k+1))
    (fy : Fits g slope N p (walk c x y k).sites)
    {B : ℝ} (one : ∀ z : Sites g slope N p 1, Strip d c z → diag g slope N p z ≤ B) :
    γ * (moment g slope N p (walk c x y (k+1)).sites).re^2 ≤
      profile g slope N p c x y (k+1) * B := by
  let a := fun _ : Fin 1 => side c x k
  let z := leftOf c a
  have hl : c ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half at hc
    omega
  have sz : Strip d c z := reverse_side hx hl _
  have fz := strip_fit (g := g) (slope := slope) (N := N) (p := p) hd (strip_mono sz hc)
  have e := unpaired hz a (walk c x y k).sites c
  change γ * (moment g slope N p (attach c a (walk c x y k).sites)).re^2 ≤ _
  rw [e]
  let Z : Chain (ravelLattice g slope N p) := ⟨1,z⟩
  have h := overlap_sq hs hz (U := walk c x y k) (V := Z) fy fz
  refine (mul_le_mul_of_nonneg_left h gp.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul gain.le (one z sz) (diag_nn hs hz fz)
    ((mul_nonneg gp.le (diag_nn hs hz fy)).trans gain.le)

end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
