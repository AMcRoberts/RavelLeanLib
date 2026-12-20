import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordResidual

/-! # Consecutive translated words on both reflection cuts -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

variable {N p n b : ℕ}


theorem advance_add {l : ℕ+} (x : Fin n → Site l) (a b : ℕ) :
    advance (advance x a) b = advance x (a+b) := by
  funext i
  simp only [advance,tsite,add_assoc,← Pi.single_add,Nat.cast_add]

theorem recut {l : ℕ+} (x : Fin n → Site l) (y : Fin b → Site l) (a b' : ℕ) :
    advance (join (advance x a) (advance y b')) b' = join (advance x (a+b')) y := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change join (advance x a) (advance y b') (Fin.castAdd _ j) + tsite l b' = _
    simp only [join,Fin.append_left]
    exact congrFun (advance_add x a b') j
  · change join (advance x a) (advance y b') (Fin.natAdd _ j) + tsite l b' = _
    simp only [join,Fin.append_right]
    funext d
    by_cases h : d = timeAxis
    · subst d
      simp only [Pi.add_apply,reflSite_time,advance,tsite,Pi.single_eq_same]
      ring
    · simp only [advance,Pi.add_apply,reflSite_space _ h,tsite,Pi.single_eq_of_ne h,
        add_zero]

def residual (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) (k : ℕ) :=
  (moment g slope N p (join (advance x k) x)).re - (moment g slope N p x).re^2

theorem recut_value (hz : 0 < traceNormalization g slope N)
    (x : Sites g slope N p n) (i j : ℕ) :
    residual g slope N p x (i+j) =
      (moment g slope N p (join (advance x i) (advance x j))).re -
        (moment g slope N p x).re^2 := by
  unfold residual
  rw [← recut x x i j,moment_shift hz]

theorem site_entry (hz : 0 < traceNormalization g slope N) (big : 3 ≤ (p+1)*(N+2))
    {x : Sites g slope N p n} {m : ℕ} (room : Room g slope N p x m)
    {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    plane g slope N p (centeredWord g slope N p (advance (advance x i) 1))
      (centeredWord g slope N p (advance (advance x j) 1)) =
      residual g slope N p x (i+j+1) := by
  have e := connected_word hz big (room.fits hi).next_inside (room.fits hj)
  rw [moment_shift hz (advance x i),moment_shift hz x i,moment_shift hz x j] at e
  have he := congrArg Complex.re e
  rw [advance_add,Complex.sub_re,Complex.ofReal_re] at he
  have a : ((moment g slope N p x) * (moment g slope N p x)).re =
      (moment g slope N p x).re^2 := by
    rw [field_integral hz x,← Complex.ofReal_mul,Complex.ofReal_re,Complex.ofReal_re,pow_two]
  rw [a] at he
  rw [show i+j+1=i+1+j by omega,recut_value hz,advance_add x i 1]
  exact he.symm

theorem half_mean (hz : 0 < traceNormalization g slope N)
    {x : Sites g slope N p n} (hx : Fits g slope N p x) :
    pairing g slope N p (word g slope N p x) (fun _ => 1) = (moment g slope N p x).re := by
  rw [field_integral hz,Complex.ofReal_re]
  unfold pairing reflForm
  apply integral_congr_ae
  filter_upwards with U
  simp only [mul_one,word,placed,field]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [clover_pos (ravel_lattice_even (g := g) slope N p) (hx i).1 (hx i).2]

theorem pairing_symm {X Y : halfField g slope N p → ℝ} (cx : Continuous X) (cy : Continuous Y) :
    pairing g slope N p X Y = pairing g slope N p Y X := by
  let W := ravelWilsonFamily g slope
  have : IsProbabilityMeasure W.haar := W.probability
  have : W.haar.IsHaarMeasure := W.invariantHaar
  exact wilson_reflForm_symm (β := W.beta N p) (ravel_lattice_even (g := g) slope N p)
    (ravel_h_ge N p) W.haar cx cy

def centeredHalf (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :=
  fun U => word g slope N p x U - (moment g slope N p x).re

theorem centeredHalf_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (x : Sites g slope N p n) :
    Continuous (centeredHalf g slope N p x) := (word_cont _ _ _ _ _).sub continuous_const

end
end Foundations.Substitutions.WilsonTick.CloverNative
