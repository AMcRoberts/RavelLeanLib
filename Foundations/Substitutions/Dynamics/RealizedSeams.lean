import Foundations.Substitutions.Dynamics.TrapSegmentBalance
import Foundations.Substitutions.UniformSourceLanguage

/-! Explicit native RealOverlap witnesses from two literal adjacencies in
ONE original supertile. The global return uses the predecessor occurrences;
the local separation is zero. Neither is replaced by lattice membership. -/
namespace PisotSpec.Subst

open Foundations.Substitutions.Dynamics.SubstitutionRecurrence

variable {n : ℕ}

/-- ca and cb in the same actual supertile give a realized seam (a,b,0).
The same-label return witness is the pair of c occurrences. -/
theorem realOverlap_seam_of_shared_predecessor (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (positive : ∀ a, 0<ell a)
    (depth : ℕ) (root a b : Fin n)
    (shared : SharedLeftNeighbour (sigma.iter depth root) a b) :
    sigma.RealOverlap beta ell (a,b,0) := by
  obtain ⟨c,⟨i,hi,hci,hai⟩,⟨j,hj,hcj,hbj⟩⟩ := shared
  have iv : i<(sigma.iter depth root).length := by omega
  have jv : j<(sigma.iter depth root).length := by omega
  refine ⟨depth,root,i+1,j+1,j,i,hi,hj,jv,iv,hcj.trans hci.symm,
    hai.symm,hbj.symm,?_,?_⟩
  · change 0=pos ell (sigma.iter depth root) (j+1)-
      (pos ell (sigma.iter depth root) j-pos ell (sigma.iter depth root) i)-
      pos ell (sigma.iter depth root) (i+1)
    rw [pos_succ ell _ j jv,pos_succ ell _ i iv,hci,hcj]
    ring
  · change (0 : ℝ)<ell a ∧ -ell b<0
    exact ⟨positive a,neg_neg_of_pos (positive b)⟩

theorem iter_eq_wordSubstitution (sigma : Subst n) (depth : ℕ) (root : Fin n) :
    sigma.iter depth root=
      Foundations.WordSubstitution.substituteIterate sigma.img depth root := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    simp only [iter,Foundations.WordSubstitution.substituteIterate_succ,ih]
    rfl

/-- Counts of the literal source block between two cut indices. -/
def sourceWindow {n : ℕ} (w : List (Fin n)) (i h : ℕ) : List (Fin n) :=
  (w.drop i).take h

private theorem ab_concat (u v : List (Fin n)) : ab (u ++ v) = ab u + ab v := by
  funext a
  simp [ab]

private theorem ab_singleton (b : Fin n) : ab [b] = Pi.single b 1 := by
  funext a
  by_cases eq : b = a
  · simp [ab,eq]
  · simp [ab,eq,Ne.symm eq]

private theorem ab_total (w : List (Fin n)) : ∑ a, ab w a = (w.length : ℤ) := by
  induction w with
  | nil => simp [ab]
  | cons b w ih =>
    rw [show b :: w = [b] ++ w from rfl,ab_concat,ab_singleton]
    simp [Pi.add_apply,Finset.sum_add_distrib,ih,add_comm]

theorem ab_take_eq_of_return {ell : Fin n → ℝ}
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    (w : List (Fin n)) (i j r s : ℕ)
    (align : pos ell w j - (pos ell w r - pos ell w s) - pos ell w i = 0) :
    ab (w.take j) - ab (w.take i) = ab (w.take r) - ab (w.take s) := by
  apply sub_eq_zero.mp
  apply faithful
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
  rw [← pos_eq_ab,← pos_eq_ab,← pos_eq_ab,← pos_eq_ab]
  linarith

/-- A literal return allows exactly one index diagonal for aligned
start pairs in the whole source word. Within that diagonal the test is
equality with the abelianization of the original return block. -/
theorem literal_return_seam_iff {ell : Fin n → ℝ}
    (faithful : ∀ D : Fin n → ℤ, (∑ a, ell a * (D a : ℝ)) = 0 → D = 0)
    (w : List (Fin n)) {i j r s : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length) (hr : r ≤ w.length) (hs : s ≤ r) :
    pos ell w j - (pos ell w r - pos ell w s) - pos ell w i = 0 ↔
      j = i + (r-s) ∧ ab (sourceWindow w i (r-s)) = ab (sourceWindow w s (r-s)) := by
  have hr' : s + (r-s) = r := by omega
  have countR : ab (w.take r) = ab (w.take s) + ab (sourceWindow w s (r-s)) := by
    conv_lhs => rw [← hr']
    rw [List.take_add, ab_concat]
    rfl
  constructor
  · intro align
    have count := ab_take_eq_of_return faithful w i j r s align
    have total := congrArg (fun x : Fin n → ℤ => ∑ a, x a) count
    simp only [Pi.sub_apply,Finset.sum_sub_distrib,ab_total,List.length_take,
      min_eq_left hi,min_eq_left hj,min_eq_left hr,min_eq_left (hs.trans hr)] at total
    have lane : j = i + (r-s) := by omega
    refine ⟨lane,?_⟩
    rw [lane,List.take_add,ab_concat,countR] at count
    simpa only [sourceWindow,add_sub_cancel_left] using count
  · rintro ⟨lane,equal⟩
    have countJ : ab (w.take j) = ab (w.take i) + ab (sourceWindow w i (r-s)) := by
      rw [lane,List.take_add,ab_concat]
      rfl
    rw [pos_eq_ab,pos_eq_ab,pos_eq_ab,pos_eq_ab,countJ,countR,equal]
    simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
    ring

/-- As the start moves one position, the return-window difference
exchanges precisely the exiting and entering original letters. -/
theorem sourceWindow_slide (w : List (Fin n)) {i h : ℕ}
    (bound : i+h < w.length) :
    ab (sourceWindow w (i+1) h) - ab (sourceWindow w i h) =
      Pi.single w[i+h] 1 - Pi.single (w[i]'(by omega)) 1 := by
  have step (j : ℕ) (hj : j < w.length) :
      ab (w.take (j+1)) = ab (w.take j) + Pi.single w[j] 1 := by
    rw [List.take_succ_eq_append_getElem hj,ab_concat,ab_singleton]
  have diff (j h : ℕ) :
      ab (sourceWindow w j h) = ab (w.take (j+h)) - ab (w.take j) := by
    rw [List.take_add,ab_concat,add_sub_cancel_left]
    rfl
  rw [diff,diff,show i+1+h = (i+h)+1 by omega,step (i+h) bound,step i (by omega)]
  abel

/-- All positional seam candidates in a pair of descendant blocks
lie in one integer interval. The counts and the diagonal gap come
from the unordered ancestral demands. -/
theorem literal_seam_slots (p q x y h : ℕ) :
    (Finset.Ico p (p+x)).filter (fun i => q ≤ i+h ∧ i+h < q+y) =
      Finset.Ico (max p (q-h)) (min (p+x) (q+y-h)) := by
  ext i
  simp only [Finset.mem_filter,Finset.mem_Ico,max_le_iff,lt_min_iff]
  omega

/-- The exact number of positional slots before imposing the
sliding-window count equality. -/
theorem card_literal_seam_slots (p q x y h : ℕ) :
    ((Finset.Ico p (p+x)).filter (fun i => q ≤ i+h ∧ i+h < q+y)).card =
      min (p+x) (q+y-h) - max p (q-h) := by
  rw [literal_seam_slots,Nat.card_Ico]

end PisotSpec.Subst
