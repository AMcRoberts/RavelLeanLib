import Mathlib

/-! Common mass commutes with the transfer of an already matched part.
This separates transport of old matches from the creation of new matches. -/

namespace Foundations.Spectral.MatchedTransport

open MeasureTheory

variable {X Y Ω : Type*}

def shared (f g : X → ℝ) : X → ℝ := fun x => min (f x) (g x)

def unmatched (f g : X → ℝ) : X → ℝ := f - shared f g

/-- The shared mass after a linear transfer is the transported old match
plus exactly the match newly made between the two residuals. -/
theorem shared_after_transfer (P : (X → ℝ) →ₗ[ℝ] (Y → ℝ)) (f g : X → ℝ) :
    shared (P f) (P g) = P (shared f g) + shared (P (unmatched f g)) (P (unmatched g f)) := by
  have comm : shared g f = shared f g := funext fun x => min_comm _ _
  have hf : P f = P (shared f g) + P (unmatched f g) := by
    rw [← map_add]
    congr 1
    unfold unmatched
    abel
  have hg : P g = P (shared f g) + P (unmatched g f) := by
    rw [← map_add]
    congr 1
    unfold unmatched
    rw [comm]
    abel
  funext y
  unfold shared
  change min (P f y) (P g y) =
    P (shared f g) y + min (P (unmatched f g) y) (P (unmatched g f) y)
  rw [congrFun hf y, congrFun hg y]
  simp only [Pi.add_apply]
  rcases le_total (P (unmatched f g) y) (P (unmatched g f) y) with h | h
  · rw [min_eq_left (add_le_add le_rfl h), min_eq_left h]
  · rw [min_eq_right (add_le_add le_rfl h), min_eq_right h]

/-- A common component can be kept at the next cut for any positive
transfer. This applies even if the rest of the two profiles has no match. -/
theorem keep_shared (P : (X → ℝ) →ₗ[ℝ] (Y → ℝ))
    (positive : ∀ h : X → ℝ, (∀ x, 0 ≤ h x) → ∀ y, 0 ≤ P h y)
    (f g : X → ℝ) (y : Y) : P (shared f g) y ≤ shared (P f) (P g) y := by
  have h₁ : ∀ x, 0 ≤ unmatched f g x := fun x => sub_nonneg.mpr (min_le_left _ _)
  have h₂ : ∀ x, 0 ≤ unmatched g f x := fun x => sub_nonneg.mpr (min_le_left _ _)
  rw [shared_after_transfer]
  exact le_add_of_nonneg_right (le_min (positive _ h₁ y) (positive _ h₂ y))

/-- Auxiliary proposals can be coupled arbitrarily. The common child mass
of their normalized conditional rows survives integration of the proposals. -/
theorem mix_child_match [MeasurableSpace Ω] {μ : Measure Ω} (p q : Ω → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ) :
    (∫ b, min (p b) (q b) ∂μ) ≤ min (∫ b, p b ∂μ) (∫ b, q b ∂μ) := by
  have hm : Integrable (fun b => min (p b) (q b)) μ := hp.inf hq
  exact le_min (integral_mono hm hp fun _ => min_le_left _ _)
    (integral_mono hm hq fun _ => min_le_right _ _)

/-- Re-reading a relative residual on the next cut is a conditional mean
under the baseline bridge. The normalizer is the actual baseline mass. -/
theorem relative_residual_at_cut [MeasurableSpace X] {μ : Measure X}
    (baseline transition residual : X → ℝ)
    (h₁ : Integrable (fun x => baseline x * transition x) μ)
    (h₂ : Integrable (fun x => residual x * (baseline x * transition x)) μ)
    (pos : (∫ x, baseline x * transition x ∂μ) ≠ 0) :
    (∫ x, (1 + residual x) * baseline x * transition x ∂μ) /
        (∫ x, baseline x * transition x ∂μ) - 1 =
      ∫ x, residual x * ((baseline x * transition x) /
        (∫ y, baseline y * transition y ∂μ)) ∂μ := by
  have e (x : X) : (1 + residual x) * baseline x * transition x =
      baseline x * transition x + residual x * (baseline x * transition x) := by ring
  simp_rw [e, ← mul_div_assoc]
  rw [integral_add (f := fun x => baseline x * transition x)
    (g := fun x => residual x * (baseline x * transition x)) h₁ h₂,
    integral_div, add_div, div_self pos]
  ring

/-- The loss rate compares the newly matched mass to the current
unmatched mass. The rate is unchanged by carrying old matches forward. -/
theorem residual_iteration (r : ℕ → ℝ) {p : ℝ} (hp : p ≤ 1)
    (rate : ∀ j, r (j + 1) ≤ (1 - p) * r j) (j : ℕ) :
    r j ≤ (1 - p) ^ j * r 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
      calc
        _ ≤ (1 - p) * r j := rate j
        _ ≤ (1 - p) * ((1 - p) ^ j * r 0) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hp)
        _ = _ := by rw [pow_succ]; ring

/-- Converting a bounded score to a likelihood ratio preserves differences
up to fixed factors. -/
theorem small_score_secant {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Real.exp (-1) * |x - y| ≤ |Real.exp x - Real.exp y| ∧
      |Real.exp x - Real.exp y| ≤ Real.exp 1 * |x - y| := by
  have ordered (s t : ℝ) (hle : s ≤ t) (hs : -1 ≤ s) (ht : t ≤ 1) :
      Real.exp (-1) * (t - s) ≤ Real.exp t - Real.exp s ∧
        Real.exp t - Real.exp s ≤ Real.exp 1 * (t - s) := by
    have hlow : Real.exp t - Real.exp s =
        Real.exp s * (Real.exp (t - s) - 1) := by
      rw [mul_sub, ← Real.exp_add, show s + (t - s) = t by ring, mul_one]
    have hupp : Real.exp t - Real.exp s =
        Real.exp t * (1 - Real.exp (s - t)) := by
      rw [mul_sub, ← Real.exp_add, show t + (s - t) = s by ring, mul_one]
    constructor
    · rw [hlow]
      have h₁ : t - s ≤ Real.exp (t - s) - 1 := by
        linarith only [Real.add_one_le_exp (t - s)]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs) (sub_nonneg.mpr hle)).trans
        (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le)
    · rw [hupp]
      have h₁ : 1 - Real.exp (s - t) ≤ t - s := by
        linarith only [Real.add_one_le_exp (s - t)]
      exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) (sub_nonneg.mpr hle))
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact ordered y x h (abs_le.mp hy).1 (abs_le.mp hx).2
  · rw [abs_sub_comm x y, abs_sub_comm (Real.exp x) (Real.exp y),
      abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h))]
    exact ordered x y h (abs_le.mp hx).1 (abs_le.mp hy).2

end Foundations.Spectral.MatchedTransport
