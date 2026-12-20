import Foundations.Substitutions.WilsonTick.RavelCloverNativeRecutOrders

/-! # Locating the excess in the centered component at the first failing arity -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Recut
variable {l : ℕ+} {n b N p c : ℕ}

variable {d H k : ℕ}


def leftOf (c : ℕ) (x : Fin n → Site l) := fun i => reflSite (x i - tsite l c)

theorem unpaired (hz : 0 < traceNormalization g slope N)
    (x : Sites g slope N p n) (y : Sites g slope N p b) (c : ℕ) :
    moment g slope N p (attach c x y) =
      moment g slope N p (join y (leftOf c x)) := by
  rw [← moment_shift hz (join y _) c,field_integral hz,field_integral hz]
  apply congrArg Complex.ofReal
  apply integral_congr_ae
  filter_upwards with U
  unfold field attach join advance leftOf
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,reflSite_reflSite,sub_add_cancel]
  exact mul_comm _ _

theorem first_mean_bound (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p 1} {y : Sites g slope N p b}
    (hd : 1 ≤ d) (hx : Strip d c x) (hy : Strip d (H-c) y)
    (cut : c = siteTime (x 0)+d+1) (hc : c ≤ H) (fit : H ≤ half N p)
    {A : ℝ} (tail : diag g slope N p y ≤ A)
    (one : ∀ z : Sites g slope N p 1, siteTime (z 0) = d → diag g slope N p z ≤ A) :
    ‖moment g slope N p (attach c x y)‖ ≤ A := by
  let z := leftOf c x
  have hl : half N p ≤ (ravelLattice g slope N p).val := by
    rw [show (ravelLattice g slope N p).val = _ from ravel_lattice_even slope N p]
    unfold half
    omega
  have et : siteTime (z 0) = d := by
    unfold z leftOf
    rw [back_time _ (by omega) (hc.trans (fit.trans hl))]
    omega
  have f : Fits g slope N p z := by
    intro i
    rw [Subsingleton.elim i 0,et]
    have := hx 0
    unfold half at fit
    omega
  rw [unpaired hz]
  exact (link_max hs hz (strip_fit hd (strip_mono hy ((Nat.sub_le _ _).trans fit))) f).trans
    (max_le tail (one z et))

theorem residual_excess (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (fx : Fits g slope N p x)
    {A γ : ℝ} (bd : ‖moment g slope N p x‖ ≤ A)
    (big : A^2+γ < diag g slope N p x) :
    γ < pairing g slope N p (centeredHalf g slope N p x) (centeredHalf g slope N p x) := by
  have r := (Complex.abs_re_le_norm (moment g slope N p x)).trans bd
  have q := pow_le_pow_left₀ (abs_nonneg _) r 2
  rw [sq_abs] at q
  rw [link_center hz fx fx,← sq]
  unfold diag at big
  linarith
end Recut

end
end Foundations.Substitutions.WilsonTick.CloverNative
