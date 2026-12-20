import Mathlib

/-! Pulse response of a latest-parent clock. The signed arrival contrast
is a finite rectangle in time. A free channel translates the rectangle. -/
namespace Foundations.Substitutions.Evolution.PulseTransport
noncomputable section

def doneAt (d t : ℝ) : ℝ := if d ≤ t then 1 else 0
def rect (lo hi t : ℝ) : ℝ := if lo ≤ t ∧ t < hi then 1 else 0
def width (lo hi : ℝ) := max 0 (hi-lo)

/-- Source dates a,b and latest arrival c from all paths avoiding both.
Removing a source deletes its contribution to the maximum. -/
def interaction (a b c t : ℝ) :=
  doneAt c t - doneAt (max b c) t - doneAt (max a c) t +
    doneAt (max a (max b c)) t

theorem rectangle (a b c t : ℝ) :
    interaction a b c t = rect c (min a b) t := by
  simp only [interaction,doneAt,rect,max_le_iff,lt_min_iff]
  split_ifs <;> norm_num
  all_goals grind

/-- On a shared edge of travel time d the two source dates both
translate by d. Extra competing paths can hold the leading edge back. -/
theorem edge_width (a b c d e : ℝ) (he : 0 ≤ e) :
    width (c+d+e) (min (a+d) (b+d)) = max 0 (width c (min a b)-e) := by
  rw [min_add_add_right]
  unfold width
  rcases le_total 0 (min a b - c) with h|h
  · rw [max_eq_right h]
    congr 1
    ring
  · rw [max_eq_left h,max_eq_left (by linarith : 0-e ≤ 0),max_eq_left]
    linarith

theorem edge_subset (a b c d e t : ℝ) (he : 0 ≤ e) :
    interaction (a+d) (b+d) (c+d+e) (t+d) ≤ interaction a b c t := by
  rw [rectangle,rectangle,min_add_add_right]
  unfold rect
  split_ifs <;> grind

/-- The unadvanced corner has already fired. The three possible next
origins after both sources are removed cost 2m, m+M or 2M. -/
def bulk (m M H t : ℝ) :=
  interaction (H-m) (H-M) (max (H-2*m) (max (H-(m+M)) (H-2*M))) t

theorem bulk_shape (m M H t : ℝ) (hm : m ≤ M) :
    bulk m M H t = rect (H-2*m) (H-M) t := by
  unfold bulk
  rw [rectangle,min_eq_right (by linarith),max_eq_left (max_le (by linarith) (by linarith))]

theorem bulk_width (m M H : ℝ) :
    width (H-2*m) (H-M) = max 0 (2*m-M) := by
  unfold width; congr 1; ring

theorem cutoff (m M H : ℝ) :
    width (H-2*m) (H-M) = 0 ↔ 2*m ≤ M := by
  rw [bulk_width]
  constructor
  · intro h; linarith [le_max_right (0:ℝ) (2*m-M)]
  · intro h; exact max_eq_left (by linarith)

/-- At short coordinate 1, the 2m origin is unavailable. -/
theorem edge_strip (m M H t : ℝ) (hm : m ≤ M) :
    interaction (H-m) (H-M) (max (H-(m+M)) (H-2*M)) t =
      rect (H-(m+M)) (H-M) t := by
  rw [rectangle,min_eq_right (by linarith),max_eq_left (by linarith)]

def field (f : ℝ → ℝ) (T j t : ℝ) := f (t-j*T)

theorem translate (f : ℝ → ℝ) (T j t : ℝ) :
    field f T (j+1) (t+T) = field f T j t := by
  unfold field; congr 1; ring

/-- Local discrete continuity with outgoing flux equal to the traveling density. -/
theorem continuity (f : ℝ → ℝ) (T j t : ℝ) :
    field f T j (t+T)^2 - field f T j t^2 +
      (field f T j t^2 - field f T (j-1) t^2) = 0 := by
  have h := translate f T (j-1) t
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem wave (f : ℝ → ℝ) (T j t : ℝ) :
    field f T j (t+T) - 2*field f T j t + field f T j (t-T) =
    field f T (j+1) t - 2*field f T j t + field f T (j-1) t := by
  have a := translate f T (j-1) t
  have b := translate f T j (t-T)
  rw [sub_add_cancel] at a b
  rw [a,← b]; ring

theorem ports (a b : ℝ) :
    (a+b)^2 + (a-b)^2 = 2*(a^2+b^2) ∧
    (a+b)^2 - (a-b)^2 = 4*a*b := by constructor <;> ring

theorem equal_overlap (w lag : ℝ) :
    width (max 0 lag) (min w (lag+w)) = max 0 (w-|lag|) := by
  unfold width
  rcases le_total 0 lag with h|h
  · rw [abs_of_nonneg h,max_eq_right h,min_eq_left (by linarith)]
  · rw [abs_of_nonpos h,max_eq_left h,min_eq_right (by linarith)]
    congr 1; ring


/-- At every fixed transverse coordinate the entire interior profile
is one directional translate. H is the phase at the start of the row. -/
theorem bulk_translation (m M H j t : ℝ) (hm : m ≤ M) :
    bulk m M (H+j*M) t = field (rect (H-2*m) (H-M)) M j t := by
  rw [bulk_shape _ _ _ _ hm]
  unfold field rect
  split_ifs <;> grind

theorem row_continuity (m M H j t : ℝ) (hm : m ≤ M) :
    bulk m M (H+j*M) (t+M)^2 - bulk m M (H+j*M) t^2 +
      (bulk m M (H+j*M) t^2 - bulk m M (H+(j-1)*M) t^2) = 0 := by
  simp only [bulk_translation m M H _ _ hm]
  exact continuity _ _ _ _

theorem row_wave (m M H j t : ℝ) (hm : m ≤ M) :
    bulk m M (H+j*M) (t+M) - 2*bulk m M (H+j*M) t + bulk m M (H+j*M) (t-M) =
    bulk m M (H+(j+1)*M) t - 2*bulk m M (H+j*M) t + bulk m M (H+(j-1)*M) t := by
  simp only [bulk_translation m M H _ _ hm]
  exact wave _ _ _ _

theorem unadjusted_overlap (m M : ℝ) (h : m ≤ M) :
    max 0 (max 0 (2*m-M) - |M-m|) = max 0 (3*m-2*M) := by
  rw [abs_of_nonneg (by linarith : 0 ≤ M-m)]
  rcases le_total 0 (2*m-M) with a|a
  · rw [max_eq_right a]; congr 1; ring
  · rw [max_eq_left a, max_eq_left (by linarith : 0-(M-m) ≤ 0), max_eq_left (by linarith : 3*m-2*M ≤ 0)]

end
end Foundations.Substitutions.Evolution.PulseTransport
