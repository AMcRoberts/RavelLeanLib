import Foundations.Substitutions.Bell.FaceOrientation

/-! The first arrival starts a scan. Before the second arrival only the
earlier face is available. After it both faces share the remaining time. -/
namespace Foundations.Substitutions.Bell.FaceRace
noncomputable section

def dwell (T a b : ℝ) := min T (max 0 (b-a))
def scan (T a b : ℝ) :=
  (dwell T a b + (T - dwell T a b - dwell T b a)/2) / T

theorem scan_total {T : ℝ} (h : 0 < T) (a b : ℝ) :
    scan T a b + scan T b a = 1 := by
  unfold scan
  field_simp
  ring

theorem scan_nonneg {T : ℝ} (h : 0 < T) (a b : ℝ) :
    0 ≤ scan T a b := by
  have ha : 0 ≤ dwell T a b := le_min h.le (le_max_left _ _)
  have hb : dwell T b a ≤ T := min_le_left _ _
  exact div_nonneg (by linarith) h.le

theorem scan_early {T a b : ℝ} (h : 0 < T) (e : a ≤ b) :
    scan T a b = (1 + min T (b-a) / T)/2 := by
  unfold scan dwell
  rw [max_eq_right (sub_nonneg.mpr e),max_eq_left (sub_nonpos.mpr e),min_eq_right h.le]
  field_simp
  ring

theorem scan_recenter (T a b c : ℝ) :
    scan T (a+c) (b+c) = scan T a b := by
  simp [scan,dwell]

theorem scan_rescale (T a b : ℝ) {c : ℝ} (hc : 0 < c) :
    scan (c*T) (c*a) (c*b) = scan T a b := by
  have d (x y : ℝ) : dwell (c*T) (c*x) (c*y) = c*dwell T x y := by
    unfold dwell
    rw [← mul_sub, mul_min_of_nonneg _ _ hc.le, mul_max_of_nonneg _ _ hc.le, mul_zero]
  unfold scan
  rw [d,d,← mul_sub,← mul_sub,mul_div_assoc,← mul_add,mul_div_mul_left _ _ hc.ne']

theorem refinement_span {β : ℝ} (h : 1 < β) (T : ℝ) :
    HasSum (fun n : ℕ => T * (β⁻¹)^n) (T * β / (β-1)) := by
  have h0 : 0 < β := by linarith
  have g := (hasSum_geometric_of_lt_one (inv_nonneg.mpr h0.le)
    (inv_lt_one_of_one_lt₀ h)).mul_left T
  rw [show 1 - β⁻¹ = (β-1) / β by field_simp, inv_div, ← mul_div_assoc] at g
  exact g


/-- Use face zero on a 0,1 transition, face one on a 1,0 transition,
and split the two repeated outcomes evenly. The previous draw is private. -/
def compareScan (p q : ℝ) :=
  p * (1-q) + (p*q + (1-p)*(1-q))/2

theorem compareScan_eq (p q : ℝ) :
    compareScan p q = (1+p-q)/2 := by unfold compareScan; ring

theorem compareScan_fair {Y : Type*} [Fintype Y] (w p : Y → ℝ)
    (hw : ∑ i, w i = 1) :
    ∑ i, w i * compareScan (p i) (∑ j, w j * p j) = 1/2 := by
  simp only [compareScan_eq, ← mul_div_assoc, mul_sub, mul_add, mul_one,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw]
  ring

/-- This applies to each field separately, including biased settings. -/
theorem score_in_field (K : Subfield ℝ) (n d : Fin 4 → ℝ)
    (hn : ∀ i, n i ∈ K) (hd : ∀ i, d i ∈ K) :
    |n 0 / d 0 + n 1 / d 1 + n 2 / d 2 - n 3 / d 3| ∈ K := by
  have e (i) := K.div_mem (hn i) (hd i)
  have h := K.sub_mem (K.add_mem (K.add_mem (e 0) (e 1)) (e 2)) (e 3)
  rcases le_total 0 (n 0 / d 0 + n 1 / d 1 + n 2 / d 2 - n 3 / d 3) with a|a
  · rwa [abs_of_nonneg a]
  · rw [abs_of_nonpos a]
    exact K.neg_mem h

end
end Foundations.Substitutions.Bell.FaceRace
