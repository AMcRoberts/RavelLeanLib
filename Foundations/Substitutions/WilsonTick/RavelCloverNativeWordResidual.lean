import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordVacuum

/-! # Exact lower-order subtraction at every admissible time cut -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


def centeredWord (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  fluct g slope N p (field g slope N p x)

def price (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  plane g slope N p (centeredWord g slope N p x) (centeredWord g slope N p x)

theorem price_nonneg (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :
    0 ≤ price g slope N p x := plane_nonneg _

theorem connected_word (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hx : Inside g slope N p x) (hy : Fits g slope N p y) :
    moment g slope N p (join x y) - moment g slope N p x * moment g slope N p y =
      (plane g slope N p (centeredWord g slope N p x)
        (centeredWord g slope N p (advance y 1)) : ℂ) := by
  rw [field_plane hz big hx hy,← moment_shift hz y 1,field_integral hz x,
    field_integral hz (advance y 1),← Complex.ofReal_mul,← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (plane_vacuum (field_cont _ _ _ _ _) (field_cont _ _ _ _ _)
    (field_local big hx) (field_local big hy.next_inside)).symm

theorem connected_sq (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n} {y : Sites g slope N p b}
    (hx : Inside g slope N p x) (hy : Fits g slope N p y) :
    ‖moment g slope N p (join x y) - moment g slope N p x * moment g slope N p y‖^2 ≤
      price g slope N p x * price g slope N p (advance y 1) := by
  rw [connected_word hz big hx hy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact plane_cs (fluct_cont (field_cont _ _ _ _ _)) (fluct_cont (field_cont _ _ _ _ _))
    (PlaneLocal.fluctuate (field_local big hx)) (PlaneLocal.fluctuate (field_local big hy.next_inside))

theorem price_at_tick (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n} (hx : Fits g slope N p x) :
    price g slope N p (advance x 1) =
      (moment g slope N p (join (advance x 1) x)).re - (moment g slope N p x).re^2 := by
  have eq := connected_word hz big hx.next_inside hx
  rw [moment_shift hz x 1] at eq
  let a := ∫ U, field g slope N p x U ∂law g slope N p
  have e : moment g slope N p x = (a : ℂ) := field_integral hz x
  rw [e,← Complex.ofReal_mul] at eq
  have h := congrArg Complex.re eq
  rw [Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at h
  rw [e,Complex.ofReal_re,pow_two]
  exact h.symm

theorem price_descent (hs : 0 ≤ slope) (hz : 0 < traceNormalization g slope N)
    (big : 3 ≤ (p+1)*(N+2)) {x : Sites g slope N p n} (hx : Fits g slope N p x)
    (h : Fits g slope N p (advance x 1)) :
    price g slope N p (advance x 1) ≤
      (pairing g slope N p (word g slope N p x) (word g slope N p x) +
       pairing g slope N p (word g slope N p (advance x 1)) (word g slope N p (advance x 1))) / 2
       - (moment g slope N p x).re^2 := by
  rw [price_at_tick hz big hx,joined_moment hz h hx,Complex.ofReal_re]
  have X := word_cont g slope N p x
  have Y := word_cont g slope N p (advance x 1)
  have bound := (optimal_cost hs N p Y).1.2 _ X
  have pX := pairing_nonneg hs N p X
  have pY := pairing_nonneg hs N p Y
  refine sub_le_sub ?_ le_rfl
  apply le_of_sq_le_sq _ (div_nonneg (add_nonneg pX pY) (by norm_num))
  linarith only [bound,sq_nonneg
    (pairing g slope N p (word g slope N p x) (word g slope N p x) -
      pairing g slope N p (word g slope N p (advance x 1)) (word g slope N p (advance x 1)))]

end
end Foundations.Substitutions.WilsonTick.CloverNative
