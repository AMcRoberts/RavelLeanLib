import Mathlib

/-! Two exact nonlinear responses of an indexed cut refinement.
The change in squared interval mass measures subdivision.
A symmetric second difference of cut separation detects common cuts. -/

namespace PisotSpec.CutResponse

/-- Symmetric second difference of the separation of two cuts. -/
def response (h d : ℝ) : ℝ := |d+h|+|d-h|-2*|d|

theorem response_eq_tent (h d : ℝ) (positive : 0 ≤ h) :
    response h d = 2*max 0 (h-|d|) := by
  unfold response
  by_cases sign : 0 ≤ d
  · rw [abs_of_nonneg sign,abs_of_nonneg (add_nonneg sign positive)]
    by_cases near : d ≤ h
    · rw [abs_of_nonpos (sub_nonpos.mpr near),max_eq_right (sub_nonneg.mpr near)]
      ring
    · have far := le_of_not_ge near
      rw [abs_of_nonneg (sub_nonneg.mpr far),max_eq_left (sub_nonpos.mpr far)]
      ring
  · have dn := le_of_not_ge sign
    rw [abs_of_nonpos dn,abs_of_nonpos (sub_nonpos.mpr (dn.trans positive))]
    by_cases near : -d ≤ h
    · have ha : 0 ≤ d+h := by linarith
      rw [abs_of_nonneg ha,max_eq_right (sub_nonneg.mpr near)]
      ring
    · have far := le_of_not_ge near
      have ha : d+h ≤ 0 := by linarith
      rw [abs_of_nonpos ha,max_eq_left (sub_nonpos.mpr far)]
      ring

/-- At a scale below every nonzero offset, the response counts
exact common cuts with their original occurrence multiplicities. -/
theorem total_response_exact {E : Type*} (slots : Finset E) (offset : E → ℝ) (h : ℝ)
    (positive : 0 < h)
    (separated : ∀ e ∈ slots, offset e ≠ 0 → h ≤ |offset e|) :
    let _ : DecidablePred (fun e => offset e = 0) := Classical.decPred _
    (∑ e ∈ slots, response h (offset e)) =
      2*h*((slots.filter (fun e => offset e=0)).card : ℝ) := by
  classical
  dsimp only
  have per (e : E) (he : e ∈ slots) :
      response h (offset e) = if offset e=0 then 2*h else 0 := by
    rw [response_eq_tent _ _ positive.le]
    by_cases equal : offset e=0
    · simp [equal,positive.le]
    · rw [if_neg equal,max_eq_left (sub_nonpos.mpr (separated e he equal)),mul_zero]
  rw [Finset.sum_congr rfl per, Finset.sum_ite, Finset.sum_const_zero,add_zero,
    Finset.sum_const,nsmul_eq_mul, mul_comm]

/-- This detects an exact event on the complete list. -/
theorem positive_response_gives_common_cut {E : Type*} (slots : Finset E)
    (offset : E → ℝ) (h : ℝ) (positive : 0 < h)
    (separated : ∀ e ∈ slots, offset e ≠ 0 → h ≤ |offset e|)
    (event : 0 < ∑ e ∈ slots, response h (offset e)) : ∃ e ∈ slots, offset e=0 := by
  classical
  rw [total_response_exact slots offset h positive separated] at event
  have hit : (slots.filter (fun e => offset e=0)).Nonempty := by
    by_contra! empty
    have vanish : (slots.filter (fun e => offset e=0)).card = 0 :=
      Finset.card_eq_zero.mpr empty
    simp [vanish] at event
  obtain ⟨e,he⟩ := hit
  exact ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩

/-- The quadratic loss under a subdivision counts each pair of
different children. -/
def subdivisionLoss : List ℝ → ℝ
  | [] => 0
  | a::rest => 2*a*rest.sum + subdivisionLoss rest

theorem mass_square_subdivision (pieces : List ℝ) :
    pieces.sum^2 = (pieces.map (fun x => x^2)).sum + subdivisionLoss pieces := by
  induction pieces with
  | nil => simp [subdivisionLoss]
  | cons a rest ih =>
    simp only [List.sum_cons,List.map_cons,subdivisionLoss]
    linear_combination ih

theorem subdivisionLoss_nonnegative (pieces : List ℝ) (positive : ∀ x ∈ pieces, 0 ≤ x) :
    0 ≤ subdivisionLoss pieces := by
  induction pieces with
  | nil => simp [subdivisionLoss]
  | cons a rest ih =>
    have posRest : ∀ x ∈ rest, 0 ≤ x := fun x hx => positive x (List.mem_cons_of_mem _ hx)
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (positive a (by simp)))
      (List.sum_nonneg posRest)) (ih posRest)

theorem subdivisionLoss_strict (pieces : List ℝ) (many : 1 < pieces.length)
    (positive : ∀ x ∈ pieces, 0 < x) : 0 < subdivisionLoss pieces := by
  cases pieces with
  | nil => simp at many
  | cons a rest =>
    have posRest : ∀ x ∈ rest, 0 ≤ x := fun x hx => (positive x (List.mem_cons_of_mem _ hx)).le
    have restpositive : 0 < rest.sum := by
      cases rest with
      | nil => simp at many
      | cons b tail =>
        rw [List.sum_cons]
        exact add_pos_of_pos_of_nonneg (positive b (by simp))
          (List.sum_nonneg (fun x hx => posRest x (List.mem_cons_of_mem _ hx)))
    exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num) (positive a (by simp)))
      restpositive) (subdivisionLoss_nonnegative rest posRest)

end PisotSpec.CutResponse
