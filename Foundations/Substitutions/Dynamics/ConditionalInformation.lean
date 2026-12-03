import Mathlib

/-! Exact uncertainty drift for a finite stochastic row. The mean is defined
from the row, rather than supplied as an unproved harmonicity assertion. -/
namespace Foundations.Substitutions.Dynamics.ConditionalInformation

def uncertainty (h : ℝ) : ℝ := h * (1-h)

variable {E : Type*}

def mean (I : Finset E) (w h : E → ℝ) : ℝ := ∑ e ∈ I, w e * h e

theorem uncertainty_drift_identity (I : Finset E) (w h : E → ℝ)
    (row : (∑ e ∈ I, w e) = 1) :
    uncertainty (mean I w h) - (∑ e ∈ I, w e * uncertainty (h e)) =
      ∑ e ∈ I, w e * (h e-mean I w h)^2 := by
  let m := mean I w h
  have hp (e : E) : w e*(h e-m)^2 = w e*(h e)^2 - 2*m*(w e*h e) + m^2*w e := by ring
  have he : (∑ e ∈ I, w e*(h e-m)^2) = (∑ e ∈ I, w e*(h e)^2) - m^2 := by
    simp_rw [hp]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change (∑ e ∈ I, w e*(h e)^2) - 2*m*m + m^2*(∑ e ∈ I, w e) = _
    rw [row]
    ring
  rw [he]
  change uncertainty m - (∑ e ∈ I, w e * uncertainty (h e)) = _
  have ht (e : E) : w e * uncertainty (h e) = w e*h e - w e*(h e)^2 := by
    unfold uncertainty
    ring
  simp_rw [ht]
  rw [Finset.sum_sub_distrib]
  change uncertainty m - (m - (∑ e ∈ I, w e*(h e)^2)) = _
  unfold uncertainty
  ring

theorem uncertainty_nonincrease (I : Finset E) (w h : E → ℝ)
    (nonnegative : ∀ e ∈ I, 0 ≤ w e) (row : (∑ e ∈ I, w e) = 1) :
    (∑ e ∈ I, w e * uncertainty (h e)) ≤ uncertainty (mean I w h) := by
  have he := uncertainty_drift_identity I w h row
  have hn : 0 ≤ ∑ e ∈ I, w e*(h e-mean I w h)^2 :=
    Finset.sum_nonneg fun e he => mul_nonneg (nonnegative e he) (sq_nonneg _)
  linarith

theorem uncertainty_strict_of_revealing_move (I : Finset E) (w h : E → ℝ)
    (nonnegative : ∀ e ∈ I, 0 ≤ w e) (row : (∑ e ∈ I, w e) = 1)
    (e : E) (member : e ∈ I) (positive : 0 < w e) (reveals : h e ≠ mean I w h) :
    (∑ e ∈ I, w e * uncertainty (h e)) < uncertainty (mean I w h) := by
  have hp : 0 < w e*(h e-mean I w h)^2 := mul_pos positive (sq_pos_of_ne_zero (sub_ne_zero.mpr reveals))
  have hsum : w e*(h e-mean I w h)^2 ≤ ∑ j ∈ I, w j*(h j-mean I w h)^2 :=
    Finset.single_le_sum (f := fun j => w j*(h j-mean I w h)^2)
      (fun j hj => mul_nonneg (nonnegative j hj) (sq_nonneg _)) member
  have he := uncertainty_drift_identity I w h row
  linarith

/-- The observable-square defect of the actual averaging row. This is the
commutative finite form of the product-preservation test, not a claim that
all mass-conserving rows are reversible state symmetries. -/
def squareDefect (I : Finset E) (w h : E → ℝ) : ℝ :=
  (∑ e ∈ I, w e*(h e)^2) - (mean I w h)^2

theorem squareDefect_eq_variance (I : Finset E) (w h : E → ℝ)
    (row : (∑ e ∈ I, w e) = 1) :
    squareDefect I w h = ∑ e ∈ I, w e*(h e-mean I w h)^2 := by
  have hs : (∑ e ∈ I, w e*uncertainty (h e)) =
      mean I w h - ∑ e ∈ I, w e*(h e)^2 := by
    unfold mean
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    unfold uncertainty
    ring
  rw [← uncertainty_drift_identity I w h row,hs]
  unfold squareDefect uncertainty
  ring

/-- Exact equality case: on a positive indexed row, square preservation
requires the observable to have ONE value on all actual children. -/
theorem squareDefect_zero_iff (I : Finset E) (w h : E → ℝ)
    (positive : ∀ e ∈ I, 0 < w e) (row : (∑ e ∈ I, w e) = 1) :
    squareDefect I w h = 0 ↔ ∀ e ∈ I, h e = mean I w h := by
  rw [squareDefect_eq_variance I w h row]
  constructor
  · intro zero e he
    have ht := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j hj => mul_nonneg (positive j hj).le (sq_nonneg _))).mp zero e he
    have hz := (mul_eq_zero.mp ht).resolve_left (positive e he).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro constant
    apply Finset.sum_eq_zero
    intro e he
    rw [constant e he,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]

/-- The actual lossless observable has multiplicative transport against
EVERY other observable. Product preservation is derived from the equality
case, rather than assumed from conservation of total row mass. -/
theorem product_preserved_of_squareDefect_zero (I : Finset E) (w h g : E → ℝ)
    (positive : ∀ e ∈ I, 0 < w e) (row : (∑ e ∈ I, w e) = 1)
    (zero : squareDefect I w h = 0) :
    mean I w (fun e => h e*g e) = mean I w h * mean I w g := by
  have hc := (squareDefect_zero_iff I w h positive row).mp zero
  change (∑ e ∈ I, w e*(h e*g e)) = _
  calc
    _ = ∑ e ∈ I, w e*(mean I w h*g e) := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hc e he]
    _ = _ := by
      unfold mean
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring

theorem squareDefect_of_projection (I : Finset E) (w h : E → ℝ)
    (projection : ∀ e ∈ I, (h e)^2 = h e) :
    squareDefect I w h = uncertainty (mean I w h) := by
  have hs : (∑ e ∈ I, w e*(h e)^2) = mean I w h := by
    apply Finset.sum_congr rfl
    intro e he
    rw [projection e he]
  unfold squareDefect
  rw [hs]
  unfold uncertainty
  ring

theorem projection_squareDefect_positive (I : Finset E) (w h : E → ℝ)
    (projection : ∀ e ∈ I, (h e)^2 = h e)
    (lower : 0 < mean I w h) (upper : mean I w h < 1) :
    0 < squareDefect I w h := by
  rw [squareDefect_of_projection I w h projection]
  exact mul_pos lower (sub_pos.mpr upper)

end Foundations.Substitutions.Dynamics.ConditionalInformation
