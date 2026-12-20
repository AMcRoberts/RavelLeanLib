import Foundations.Substitutions.WilsonTick.RavelCloverNativeMixedRaw

/-! # The full normalized mixed-pair estimate is uniform in the changing physical gap -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half cost)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


theorem all_widths (hg : g.IsSimple) (hs : 0 < slope) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ a b : Letter, a ≠ some none → Scaled b →
      ∀ x y : Site (ravelLattice g slope N p), ∀ r : ℝ, 0 ≤ r → r ≤ traceRadius →
      Gap N r x y → r^8 * ‖duo g slope N p a b x y‖ ≤ B := by
  obtain ⟨B,bp,far⟩ := moving_strip hg hs
  obtain ⟨A,ap,near⟩ := raw_pair hg hs
  let T := ((g.n:ℝ)+1)^2
  refine ⟨A*2^8 + 2*(T+B*2^8),by unfold T; positivity,?_⟩
  filter_upwards [far,near] with N h k p a b ha sb x y r rp fit gap
  by_cases lo : 2 ≤ ((N:ℝ)+2)*r
  · have pos : 0 < r := rp.lt_of_ne (by intro e; rw [← e,mul_zero] at lo; norm_num at lo)
    refine (mul_le_mul_of_nonneg_left (h r pos fit lo p a b ha sb x y gap)
      (pow_nonneg rp 8)).trans ?_
    have t : 0 ≤ T := sq_nonneg _
    have j : r^8*T ≤ T := mul_le_of_le_one_left t (pow_le_one₀ rp (fit.trans radius_lt.le))
    have w : r^8*(B/(r/2)^8) = B*2^8 := by field_simp
    change r^8 * (2 * max T (B/(r/2)^8)) ≤ _
    rw [mul_left_comm,mul_max_of_nonneg _ _ (by positivity : 0 ≤ r^8)]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le (j.trans (le_add_of_nonneg_right (by positivity))) (w.trans_le (le_add_of_nonneg_left t))
  have hb : b ≠ some none := by rcases sb with rfl|rfl <;> decide
  refine (mul_le_mul_of_nonneg_left (k p a b ha hb x y) (pow_nonneg rp 8)).trans ?_
  rw [mul_left_comm,← mul_pow,mul_comm r]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_not_ge lo) 8) ap.le) ?_
  exact le_add_of_nonneg_right (by unfold T; positivity)

theorem clock_control_all (hg : g.IsSimple) (hs : 0 < slope) (v : Letters 2)
    (canonical : ∀ i, v i ≠ some none) (sc : ∃ i, Scaled (v i)) :
    ∃ B > (0:ℝ), ∀ᶠ N in atTop, ∀ p, ∀ z : Sites g slope N p 2,
      ‖clockWeight p (locate (family g slope) N p z)‖ * ‖entry g slope v N p z‖ ≤ B := by
  obtain ⟨B,bp,cap⟩ := all_widths hg hs
  refine ⟨B,bp,?_⟩
  filter_upwards [cap] with N h p z
  let r := min traceRadius ((tickDistance (z 1-z 0):ℝ)/(2*((N:ℝ)+2)))
  have rp : 0 ≤ r := le_min radius_pos.le (by positivity)
  have gap : Gap N r (z 1) (z 0) :=
    (le_div_iff₀' (by positivity : 0 < 2*((N:ℝ)+2))).mp (min_le_right _ _)
  have w : ‖clockWeight p (locate (family g slope) N p z)‖ = r^8 := by
    change ‖clockWeight p (pairPlace (criticalFamily g slope) N p z)‖ = _
    rw [clockWeight,radius_at_pair (g := g) (slope := slope) (N := N) (p := p) z,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg rp 8)]
  have eq : entry g slope v N p z = duo g slope N p (v 0) (v 1) (z 0) (z 1) := by
    unfold duo
    rw [show ![v 0,v 1] = v by funext j; fin_cases j <;> rfl,
      show ![z 0,z 1] = z by funext j; fin_cases j <;> rfl]
  rw [w,eq]
  obtain ⟨i,hi⟩ := sc
  fin_cases i
  · rw [duo_swap]
    exact h p _ _ (canonical _) hi _ _ r rp (min_le_left _ _) gap
  unfold Gap at gap
  rw [ticks_reverse] at gap
  exact h p _ _ (canonical _) hi _ _ r rp (min_le_left _ _) gap

end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
